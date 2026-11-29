cmake_minimum_required(VERSION 3.20)
project(sofia LANGUAGES C)
add_library(sofia STATIC sofia.c)
install(TARGETS sofia ARCHIVE DESTINATION lib)
