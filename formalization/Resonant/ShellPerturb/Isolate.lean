module
public import Resonant.ShellPerturb.Test

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

namespace BlockAt
variable (P₀ : BlockAt S p U k l C r ε γ)
include P₀


lemma band (A' : Resolution (meanBase hd) h (U h)) :
    Band A' (offset N l) (S.val l) r := by
  obtain ⟨A⟩ := resolution (RadialGround.base N S.dim) S.pos S.regular
  have hw := P₀.window
  have hc := S.count (P₀.loc.before hw.radius)
  have hy := zonal_unit (zonal S.dimension l)
  have hf := first A hc ⟨_,hy.mode S⟩
  have ht : S.val l ≤ 1 := by linarith [P₀.loc.low,hw.radius]
  constructor
  · intro i hi
    have hi' := (before A hc).mpr hi
    have hg := P₀.loc.gap S ⟨_,A.mode i⟩ hi'.ne
    rw [abs_of_neg (sub_neg.mpr hi')] at hg
    have hh := P₀.ready.close A A' (min_le_of_left_le (hi'.le.trans ht))
    linarith [(abs_le.mp hh).2,hw.coarse]
  rw [← hf]
  exact (P₀.ready.close A A' (min_le_of_left_le (hf.le.trans ht))).trans hw.coarse

lemma isolate (A' : Resolution (meanBase hd) h (U h)) (hy : Zonal N l Y) :
    Isolated A' (offset N l) (γ/16) ∧
    1/2 < Pairing (shell N) (A'.fields (offset N l)) (angularLift (S.state l) Y) ^ 2 ∧
    |A'.val (offset N l)-(S.val l + shift (change U R p h) (S.state l)*value N l)| ≤ γ/32 := by
  have hw := P₀.window
  have hu := (zonal_unit hy).mode S
  have hl : S.val l ≤ 1 := by linarith [P₀.loc.low,hw.radius]
  have hq := P₀.ready.to_seed A' hu hl
  have he := amplitude A' hq P₀.ready.right P₀.ready.small hw.radius hw.small
    P₀.loc.low (hw.near.trans (mul_le_mul_of_nonneg_left (by linarith [hw.tiny]) hw.radius.le))
  exact (P₀.band A').select hw.positive hw.inside
    (hw.threshold S.dimension S.pos P₀.size _) (classical_cont hu.1) hu.2.1
    (fun i => P₀.test hd A'.reg hy (A'.mode i)) he

lemma coarse (A' : Resolution (meanBase hd) h (U h)) :
    |A'.val (offset N l)-S.val l| ≤ h^3 := by
  obtain ⟨A⟩ := resolution (RadialGround.base N S.dim) S.pos S.regular
  have hw := P₀.window
  have hf := first A (S.count (P₀.loc.before hw.radius)) ⟨_,(zonal_unit (zonal S.dimension l)).mode S⟩
  rw [← hf]
  exact P₀.ready.close A A' (min_le_of_left_le (by linarith [P₀.loc.low,hw.radius]))

end BlockAt


end Corner.ShellPerturb
