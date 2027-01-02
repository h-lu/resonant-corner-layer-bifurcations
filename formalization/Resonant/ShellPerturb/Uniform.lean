module
public import Resonant.ShellPerturb.Scales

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


def Zone (v : Normal) (N l : ℕ) (d h : ℝ) :=
  N ≤ l ∧ |h^2 * eigen N l - v.a| ≤ d

theorem uniform (h₃ : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (H : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∃ δ > 0, ∃ M > 0, ∃ L > 0, ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∃ S : System N h (R h) (ShellInvariant.potential R h) δ, ∀ l, Zone v N l (width v.a δ) h →
      |S.val l - (h^2*eigen N l-v.a)| ≤ M*h^2 ∧
      ∃ C r, BlockAt S (seed N k I χ) U k l C r (L*h^k) (c*h^(k+3)) := by
  have ha := hv.2.2.2.2.1
  obtain ⟨η,hη,_,δ,hδ,M,hM,ht⟩ := RadialApprox.radial h₃ hv D
  obtain ⟨C,hC,hT⟩ := ready h₃ hv hk H D
  have hb : 0 < Real.sqrt v.a/18 := by positivity
  have he : 0 < 2*Real.sqrt v.a := by positivity
  have hn := hk.1
  refine ⟨δ,hδ,M,hM,C/(Real.sqrt v.a/18),div_pos hC hb,_,separation_pos h₃ he,?_⟩
  filter_upwards [ht,hT,windows h₃ (show N+3 ≤ k by omega) hC hb he,
    locate (N := N) hδ (Real.sqrt v.a/18) hM,SeedEstimate.negative h₃ hv hk H D hη hM]
    with h ht hT hw hl hs
  obtain ⟨S,hS⟩ := ht
  refine ⟨S,fun l hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := scales (by omega) hz.1 S.pos ha hz.2
  have hu := (le_abs_self _).trans (hz.2.trans (min_le_right ..))
  have h₄ := hu.trans (min_le_left ..)
  have hf : h^2*eigen N l ≤ v.a + δ/2 := by linarith
  have hm := (hS l hf).2.1
  have hw' := hw l (by have := hz.1; omega) h₂
  have hl' := hl l h₁ _ _ (hu.trans (min_le_right ..)) h₄ hm
  exact ⟨hm,C,_,hT,hw',hl',hs δ S hS l (by linarith [hl'.low,hw'.radius]) hf⟩


end Corner.ShellPerturb
