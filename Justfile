
# Tini-Oktavy — canonical quality gate

set shell := ["fish", "-c"]

default:
    echo "==> Formatting Nix"
    nixfmt flake.nix; or exit 1

    echo "==> Linting Nix"
    statix check flake.nix; or exit 1
    deadnix flake.nix; or exit 1

    echo "==> Checking Nix formatting"
    nixfmt --check flake.nix; or exit 1

    echo "==> Validating Nix flake"
    nix flake check path:.; or exit 1

    echo "==> Building Lean"
    lake build; or exit 1

    echo "==> Running Lean executable"
    lake exe tini_oktavy; or exit 1

    echo "==> Tini-Oktavy: all checks passed!"
