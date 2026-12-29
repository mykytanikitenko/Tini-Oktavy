{
  description = "Tini-Oktavy - Reproducible Lean 4 development environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs =
    { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];

      forAllSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = import nixpkgs {
            inherit system;
          };
        in
        {
          default = pkgs.mkShell {
            packages = with pkgs; [
              # Lean
              elan

              # Shell and task runner
              fish
              just

              # Git
              git

              # Nix formatting and linting
              nixfmt-rfc-style
              nil
              statix
              deadnix

              # Environment management
              direnv
              nix-direnv

              # Build utilities
              gnumake

              coreutils
            ];

            # Enter Fish automatically
            # Disable when running non-interactive commands.
            shellHook = ''
              export SHELL="${pkgs.fish}/bin/fish"

              echo ""
              echo "  Tini-Oktavy development environment"
              echo "  Lean: $(lean --version)"
              echo "  Lake: $(lake --version)"
              echo "  Just: $(just --version)"
              echo ""
              echo "  Run 'just' to see available commands."

              if [[ $- == *i* ]] && [[ -z "$IN_NIX_SHELL_FISH" ]]; then
                export IN_NIX_SHELL_FISH=1
                exec fish --init-command "source $PWD/nix/config/fish/config.fish"
              fi
            '';
          };
        }
      );
    };
}
