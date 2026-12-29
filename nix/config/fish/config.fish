
# Tini-Oktavy Fish configuration

# Friendly greeting
function fish_greeting
    echo "Welcome to Tini-Oktavy!"
end

# Useful aliases
alias ll "ls -lah"
alias la "ls -A"

# Lean shortcuts
alias lb "lake build"
alias lc "lake clean"
alias lr "lake exe tini_oktavy"

# Just shortcuts
alias j "just"
alias jb "just build"
alias jt "just test"

# Nix formatting
alias nf "nixfmt flake.nix"

# Git shortcuts
alias gs "git status"
alias ga "git add"
alias gc "git commit"
