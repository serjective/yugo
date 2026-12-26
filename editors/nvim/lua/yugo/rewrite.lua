-- On-demand project rewrites use the standalone tool, even with LSP disabled.
local M = {}
local api = vim.api

local function warn(message)
  vim.notify('Yugo rewrite: ' .. message, vim.log.levels.WARN)
end

local function saved(root, rules)
  for _, buf in ipairs(api.nvim_list_bufs()) do
    if api.nvim_buf_is_loaded(buf) and vim.bo[buf].modified then
      local file = api.nvim_buf_get_name(buf)
      if file == rules or file == root .. '/yugo.toml' or file == root .. '/yugo.lock'
        or vim.startswith(file, root .. '/src/') then
        warn('save ' .. file .. ' before reviewing edits')
        return false
      end
    end
  end
  return true
end

local function preview(tool, root, rules, digest, done)
  local cmd = { tool, '--package', root, '--rules', rules, '--workspace-edit' }
  if digest then
    vim.list_extend(cmd, { '--expect-preview', digest })
  end
  local ok, problem = pcall(vim.system, cmd, { cwd = root, timeout = 60000 }, vim.schedule_wrap(function(result)
    local success = result.code == 0
    local decoded, plan = pcall(vim.json.decode, success and result.stdout or result.stderr)
    if not success or not decoded then
      local diagnostic = decoded and plan.diagnostics and plan.diagnostics[1]
      if diagnostic then
        local at = diagnostic.range or {}
        local location = at.file and string.format('%s:%d:%d ', at.file, at.line, at.column) or ''
        warn(location .. diagnostic.code .. ' ' .. diagnostic.message)
      else
        warn('tool failed or timed out: ' .. (result.stderr or ''):sub(1, 500))
      end
      return done(nil)
    end
    if plan.schemaVersion ~= 1 or plan.positionEncoding ~= 'utf-16'
      or not (plan.previewDigest or ''):match('^sha256:%x+$')
      or (digest and plan.previewDigest ~= digest) then
      warn('invalid or stale preview, rerun :YugoRewrite')
      return done(nil)
    end
    done(plan)
  end))
  if not ok then
    warn(problem)
    done(nil)
  end
end

local function contents(buf)
  local eol = vim.bo[buf].fileformat == 'dos' and '\r\n' or '\n'
  local lines = api.nvim_buf_get_lines(buf, 0, -1, false)
  return table.concat(lines, eol) .. (vim.bo[buf].endofline and eol or '')
end

local function apply(root, rules, plan, review)
  local buffers = {}
  -- Loading a file can run autocommands. Load every target before validating
  -- any buffer so an earlier target cannot silently go stale during loading.
  for i, doc in ipairs(plan.documents) do
    if not vim.startswith(doc.file, root .. '/src/') or not vim.endswith(doc.file, '.yugo')
      or vim.uv.fs_realpath(doc.file) ~= doc.file then
      return warn('unexpected source path ' .. doc.file)
    end
    buffers[i] = vim.fn.bufadd(doc.file)
    vim.fn.bufload(buffers[i])
  end
  if not saved(root, rules) or not api.nvim_buf_is_loaded(review) then
    return
  end
  for i, doc in ipairs(plan.documents) do
    local buf = buffers[i]
    if not api.nvim_buf_is_loaded(buf) or not vim.bo[buf].modifiable or vim.bo[buf].readonly
      or vim.fn.sha256(contents(buf)) ~= doc.sha256 then
      return warn('unavailable or changed source ' .. doc.file .. ', rerun :YugoRewrite')
    end
  end
  for i, doc in ipairs(plan.documents) do
    vim.lsp.util.apply_text_edits(doc.edits, buffers[i], plan.positionEncoding)
  end
  api.nvim_buf_delete(review, { force = true })
  vim.notify('Applied Yugo edits. Review and save the modified buffers.')
end

local function show(tool, root, rules, plan)
  if not plan then
    return
  end
  if #plan.documents == 0 then
    return vim.notify('No Yugo rewrite matches.')
  end
  local lines = { 'Yugo rewrite    a apply to buffers    q cancel', '' }
  for _, doc in ipairs(plan.documents) do
    table.insert(lines, '--- ' .. doc.file:sub(#root + 2))
    for _, edit in ipairs(doc.edits) do
      local at = edit.range.start
      table.insert(lines, string.format('@@ %d:%d @@', at.line + 1, at.character + 1))
      for _, entry in ipairs({ { '- ', edit.original }, { '+ ', edit.newText } }) do
        for line in vim.gsplit(entry[2], '\r?\n') do
          table.insert(lines, entry[1] .. line)
        end
      end
    end
  end
  vim.cmd('botright new')
  local buf = api.nvim_get_current_buf()
  vim.bo[buf].buftype = 'nofile'
  vim.bo[buf].bufhidden = 'wipe'
  vim.bo[buf].swapfile = false
  vim.bo[buf].filetype = 'diff'
  api.nvim_buf_set_lines(buf, 0, -1, false, lines)
  vim.bo[buf].modifiable = false
  vim.keymap.set('n', 'q', function()
    api.nvim_buf_delete(buf, { force = true })
  end, { buffer = buf, desc = 'Cancel Yugo rewrite' })
  local busy = false
  vim.keymap.set('n', 'a', function()
    if busy or not saved(root, rules) then
      return
    end
    busy = true
    preview(tool, root, rules, plan.previewDigest, function(checked)
      busy = false
      if checked and api.nvim_buf_is_loaded(buf) then
        apply(root, rules, checked, buf)
      end
    end)
  end, { buffer = buf, desc = 'Apply reviewed Yugo edits to buffers' })
end

function M.review(tool, file)
  local root = vim.fs.root(0, { 'yugo.toml' })
  if not root then
    return warn('open a file in a Yugo project first')
  end
  root = vim.uv.fs_realpath(root)
  local rules = vim.fn.fnamemodify(file, ':p')
  if saved(root, rules) then
    preview(tool, root, rules, nil, function(plan)
      show(tool, root, rules, plan)
    end)
  end
end

return M
