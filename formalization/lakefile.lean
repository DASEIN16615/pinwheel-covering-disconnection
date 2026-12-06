import Lake
open Lake DSL

package «pinwheel-covering» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «PinwheelCovering» where
  roots := #[`PinwheelCovering]
