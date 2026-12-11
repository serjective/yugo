// MetalKit owns the window and presentation. All scene generation is in ottoman_saturn.yugo.
#include "ottoman_saturn.h"
#import <AppKit/AppKit.h>
#import <MetalKit/MetalKit.h>
#import <QuartzCore/QuartzCore.h>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

static void fail(NSString* message) {
    fprintf(stderr, "Ottoman Saturn: %s\n", message.UTF8String);
    exit(1);
}

static void finish(id<MTLCommandBuffer> commands) {
    [commands commit];
    [commands waitUntilCompleted];
    if (commands.status != MTLCommandBufferStatusCompleted) {
        fail(commands.error.localizedDescription ?: @"Metal command failed");
    }
}

static id<MTLFunction> entry(id<MTLLibrary> library, unsigned index) {
    auto constants = [MTLFunctionConstantValues new];
    bool traps = false;
    [constants setConstantValue:&traps type:MTLDataTypeBool atIndex:YUGO_TRAPS_CONSTANT];
    NSError* error = nil;
    auto function = [library newFunctionWithName:@(ottoman_saturn_entries[index].symbol)
                                  constantValues:constants
                                           error:&error];
    if (!function) {
        fail(error.localizedDescription);
    }
    return function;
}

struct Observatory {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLTexture> clouds;
    id<MTLRenderPipelineState> pipeline;

    explicit Observatory(NSString* shader) {
        device = MTLCreateSystemDefaultDevice();
        if (!device) {
            fail(@"A Metal device is required.");
        }
        queue = [device newCommandQueue];
        if (!queue) {
            fail(@"Could not create the Metal command queue.");
        }
        NSError* error = nil;
        auto source = [NSString stringWithContentsOfFile:shader
                                                encoding:NSUTF8StringEncoding
                                                   error:&error];
        if (!source) {
            fail(error.localizedDescription);
        }
        auto options = [MTLCompileOptions new];
        options.languageVersion = MTLLanguageVersion3_1;
        auto library = [device newLibraryWithSource:source options:options error:&error];
        if (!library) {
            fail(error.localizedDescription);
        }
        auto desc = [MTLRenderPipelineDescriptor new];
        desc.vertexFunction = entry(library, ottoman_saturn_Main_sky_triangle);
        desc.fragmentFunction = entry(library, ottoman_saturn_Main_observatory);
        desc.colorAttachments[0].pixelFormat = MTLPixelFormatBGRA8Unorm;
        pipeline = [device newRenderPipelineStateWithDescriptor:desc error:&error];
        if (!pipeline) {
            fail(error.localizedDescription);
        }

        // Compute into tightly packed half-float texels, then copy to a filterable texture.
        constexpr uint32_t w = 1536, h = 768;
        constexpr size_t row = w * sizeof(ottoman_saturn_simd_Vector_f16_4);
        auto atlas = [device newBufferWithLength:row * h options:MTLResourceStorageModePrivate];
        auto image =
            [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float
                                                               width:w
                                                              height:h
                                                           mipmapped:NO];
        image.storageMode = MTLStorageModePrivate;
        image.usage = MTLTextureUsageShaderRead;
        clouds = [device newTextureWithDescriptor:image];
        if (!atlas || !clouds) {
            fail(@"Could not allocate the cloud atlas.");
        }
        auto state = [device
            newComputePipelineStateWithFunction:entry(library, ottoman_saturn_Main_bake_clouds)
                                          error:&error];
        if (!state) {
            fail(error.localizedDescription);
        }
        auto commands = [queue commandBuffer];
        auto compute = [commands computeCommandEncoder];
        ottoman_saturn_Main_bake_clouds_arguments args = {{atlas.gpuAddress, w * h}};
        YugoDispatch grid = {{w, h, 1}, {16, 8, 1}};
        [compute setComputePipelineState:state];
        [compute setBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [compute setBytes:&grid length:sizeof grid atIndex:YUGO_DISPATCH_BUFFER];
        [compute useResource:atlas usage:MTLResourceUsageWrite];
        [compute dispatchThreads:MTLSizeMake(w, h, 1) threadsPerThreadgroup:MTLSizeMake(16, 8, 1)];
        [compute endEncoding];
        auto blit = [commands blitCommandEncoder];
        [blit copyFromBuffer:atlas
                   sourceOffset:0
              sourceBytesPerRow:row
            sourceBytesPerImage:row * h
                     sourceSize:MTLSizeMake(w, h, 1)
                      toTexture:clouds
               destinationSlice:0
               destinationLevel:0
              destinationOrigin:MTLOriginMake(0, 0, 0)];
        [blit endEncoding];
        finish(commands);
    }

    id<MTLCommandBuffer> frame(id<MTLTexture> target, float time, float yaw, float elevation,
                               float zoom) {
        auto commands = [queue commandBuffer];
        auto pass = [MTLRenderPassDescriptor renderPassDescriptor];
        pass.colorAttachments[0].texture = target;
        pass.colorAttachments[0].loadAction = MTLLoadActionClear;
        pass.colorAttachments[0].clearColor = MTLClearColorMake(0, 0, 0, 0);
        pass.colorAttachments[0].storeAction = MTLStoreActionStore;
        auto encoder = [commands renderCommandEncoderWithDescriptor:pass];
        ottoman_saturn_Main_observatory_arguments args = {};
        args.clouds = {clouds.gpuResourceID._impl, uint32_t(clouds.width), uint32_t(clouds.height)};
        args.camera = {float(target.width), float(target.height), time, yaw, elevation, zoom};
        [encoder setRenderPipelineState:pipeline];
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:clouds usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
        [encoder endEncoding];
        return commands;
    }
};

static constexpr float initialElevation = 0.36f;

static void capture(Observatory& scene, NSString* path, float seconds) {
    constexpr NSUInteger w = 1440, h = 900;
    auto desc = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
                                                                   width:w
                                                                  height:h
                                                               mipmapped:NO];
    desc.storageMode = MTLStorageModeShared;
    desc.usage = MTLTextureUsageRenderTarget;
    auto target = [scene.device newTextureWithDescriptor:desc];
    if (!target) {
        fail(@"Could not allocate the capture texture.");
    }
    finish(scene.frame(target, seconds, 0, initialElevation, 1));
    std::vector<uint8_t> bytes(w * h * 4);
    [target getBytes:bytes.data()
         bytesPerRow:w * 4
          fromRegion:MTLRegionMake2D(0, 0, w, h)
         mipmapLevel:0];
    auto bitmap = [[NSBitmapImageRep alloc] initWithBitmapDataPlanes:nil
                                                          pixelsWide:w
                                                          pixelsHigh:h
                                                       bitsPerSample:8
                                                     samplesPerPixel:4
                                                            hasAlpha:YES
                                                            isPlanar:NO
                                                      colorSpaceName:NSDeviceRGBColorSpace
                                                         bytesPerRow:w * 4
                                                        bitsPerPixel:32];
    if (!bitmap) {
        fail(@"Could not allocate the PNG bitmap.");
    }
    auto dst = bitmap.bitmapData;
    for (size_t i = 0; i < bytes.size(); i += 4) {
        dst[i] = bytes[i + 2];
        dst[i + 1] = bytes[i + 1];
        dst[i + 2] = bytes[i];
        dst[i + 3] = bytes[i + 3];
    }
    auto png = [bitmap representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
    NSError* error = nil;
    if (![png writeToFile:path options:NSDataWritingAtomic error:&error]) {
        fail(error.localizedDescription ?: @"Could not encode the PNG.");
    }
}

@interface SkyView : MTKView <MTKViewDelegate>
- (instancetype)initWithScene:(Observatory*)scene;
@end

@implementation SkyView {
    Observatory* _scene;
    double _last, _time;
    float _yaw, _elevation, _zoom;
}
- (instancetype)initWithScene:(Observatory*)scene {
    self = [super initWithFrame:NSMakeRect(0, 0, 1040, 650) device:scene->device];
    if (self) {
        _scene = scene;
        _zoom = 1;
        _elevation = initialElevation;
        _last = CACurrentMediaTime();
        self.colorPixelFormat = MTLPixelFormatBGRA8Unorm;
        self.colorspace = NSColorSpace.sRGBColorSpace.CGColorSpace;
        self.preferredFramesPerSecond = 60;
        self.delegate = self;
    }
    return self;
}
- (BOOL)acceptsFirstResponder {
    return YES;
}
- (void)mtkView:(MTKView*)view drawableSizeWillChange:(CGSize)size {
}
- (void)drawInMTKView:(MTKView*)view {
    const double now = CACurrentMediaTime();
    if (!self.paused) {
        _time += std::min(now - _last, 0.1);
    }
    _last = now;
    auto drawable = view.currentDrawable;
    if (drawable) {
        auto frame = _scene->frame(drawable.texture, float(_time), _yaw, _elevation, _zoom);
        [frame presentDrawable:drawable];
        [frame commit];
    }
}
- (void)mouseDragged:(NSEvent*)event {
    _yaw -= float(event.deltaX) * 0.007f;
    _elevation = std::clamp(_elevation + float(event.deltaY) * 0.004f, 0.065f, 1.35f);
    if (self.paused) {
        [self setNeedsDisplay:YES];
    }
}
- (void)scrollWheel:(NSEvent*)event {
    _zoom = std::clamp(_zoom * std::exp(float(event.scrollingDeltaY) * 0.012f), 0.6f, 2.4f);
    if (self.paused) {
        [self setNeedsDisplay:YES];
    }
}
- (void)keyDown:(NSEvent*)event {
    NSString* key = event.charactersIgnoringModifiers.lowercaseString;
    if ([key isEqualToString:@" "]) {
        if (!event.isARepeat) {
            self.paused = !self.paused;
            self.enableSetNeedsDisplay = self.paused;
            _last = CACurrentMediaTime();
        }
    } else if ([key isEqualToString:@"r"]) {
        _time = _yaw = 0;
        _zoom = 1;
        _elevation = initialElevation;
        self.enableSetNeedsDisplay = NO;
        self.paused = NO;
        _last = CACurrentMediaTime();
    } else if (event.keyCode == 53 || [key isEqualToString:@"q"]) {
        [NSApp terminate:nil];
    } else {
        [super keyDown:event];
    }
}
@end

@interface WindowDelegate : NSObject <NSWindowDelegate>
@end
@implementation WindowDelegate
- (void)windowWillClose:(NSNotification*)notification {
    [NSApp terminate:nil];
}
@end

int main(int argc, char** argv) {
    @autoreleasepool {
        if (argc < 2 ||
            (argc != 2 && !(argc >= 4 && argc <= 5 && !strcmp(argv[2], "--snapshot")))) {
            fprintf(stderr, "usage: run.sh [--snapshot image.png [seconds]]\n");
            return 2;
        }
        float seconds = 0;
        if (argc == 5) {
            char* end = nullptr;
            seconds = strtof(argv[4], &end);
            if (end == argv[4] || *end || !std::isfinite(seconds) || seconds < 0 ||
                seconds > 86400) {
                fprintf(stderr, "Snapshot time must be between 0 and 86400 seconds.\n");
                return 2;
            }
        }
        Observatory scene(@(argv[1]));
        if (argc >= 4) {
            capture(scene, @(argv[3]), seconds);
            return 0;
        }
        [NSApplication sharedApplication];
        [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
        auto view = [[SkyView alloc] initWithScene:&scene];
        auto window = [[NSWindow alloc]
            initWithContentRect:view.frame
                      styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable
                        backing:NSBackingStoreBuffered
                          defer:NO];
        WindowDelegate* __attribute__((objc_precise_lifetime)) delegate = [WindowDelegate new];
        window.delegate = delegate;
        window.releasedWhenClosed = NO;
        window.title = @"Ottoman Saturn";
        window.subtitle =
            @"Drag to orbit   ·   Scroll to zoom   ·   Space to pause   ·   R to reset";
        window.contentMinSize = NSMakeSize(420, 300);
        window.contentView = view;
        [window makeFirstResponder:view];
        [window center];
        [window makeKeyAndOrderFront:nil];
        [NSApp activateIgnoringOtherApps:YES];
        [NSApp run];
    }
    return 0;
}
