module
public import Resonant.ShellPerturb.Rotate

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

variable {e₀ : E N ≃ₗᵢ[ℝ] E N}


def Axial (p : Field N) :=
  ∀ g : E N ≃ₗᵢ[ℝ] E N, g (pole N) = pole N → ShellInvariant.Fixed g (shell N).closed p

lemma mode_comp (hN : 2 ≤ N) (g : E N ≃ₗᵢ[ℝ] E N)
    (hv : ShellInvariant.Fixed g (shell N).closed (Z ((shell N).mean p) U h))
    (hm : Mode ((shell N).mean p) h (U h) b ψ) :
    Mode ((shell N).mean p) h (U h) b (ψ ∘ g) := by
  refine ⟨classical_comp hN g hm.1,(pairing_comp g ψ ψ).trans hm.2.1,fun x hx => ?_⟩
  have he := hv x (subset_closure hx)
  simp only [Z] at he
  change _ = b * ψ (g x)
  rw [← hm.2.2 (g x) (inside_map g hx),P,Lin,P,Lin,← lap_comp,Function.comp_apply]
  rw [add_div,add_div,mul_div_right_comm (2*_ : ℝ) (ψ _),mul_div_right_comm (2*_ : ℝ) (ψ _),he]

lemma identical (A : Resolution B h u) (hc : Count B.d h u {b} 1)
    (hψ : Mode B.d h u b ψ) (hφ : Mode B.d h u b φ)
    (hw : ContinuousOn w B.d.closed) (he : Pairing B.d φ w = Pairing B.d ψ w)
    (hn : Pairing B.d ψ w ≠ 0) : Same B.d φ ψ := by
  have hv := sample_acts B A.pos A.reg hψ
  have hf := sample_acts B A.pos A.reg hφ
  rw [← base_sample A] at hv hf
  have hs := Isolate.simple_of_count A hc hv (sample_unit B hψ)
  have hp := read_sample B (classical_cont hψ.1)
  have hq := read_sample B (classical_cont hφ.1)
  rcases hs.sign ((Crossing.fixed_acts A.pos ..).mpr hf) (sample_unit B hφ) with h|h
  · rw [h] at hq
    exact hq.eq hp
  have ht := read_sample B hw
  rw [← pair_rep hq ht,h,map_neg,neg_apply,pair_rep hp ht] at he
  exact (hn (by linarith)).elim

lemma lift_fixed (hy : Zonal N l Y) (hg : e₀ (pole N) = pole N) (f : Line) :
    angularLift f Y ∘ e₀ = angularLift f Y := by
  ext x
  simp only [Function.comp_apply,angularLift,e₀.norm_map,← e₀.map_smul,hy.2.2.2.2.2 _ hg]

lemma invariant (hN : 2 ≤ N) (A : Resolution (meanBase hd) h (U h))
    (hc : Count ((shell N).mean p) h (U h) {b} 1)
    (hm : Mode ((shell N).mean p) h (U h) b ψ)
    (hv : Axial (Z ((shell N).mean p) U h)) (hy : Zonal N l Y)
    (hf : ContinuousOn f band) (hn : Pairing (shell N) ψ (angularLift f Y) ≠ 0) :
    Axial ψ := by
  intro g hg
  have hh := pairing_comp g ψ (angularLift f Y)
  rw [lift_fixed hy hg] at hh
  exact identical A hc hm (mode_comp hN g (hv g hg) hm)
    (lift_cont hf hy.1.continuous.continuousOn) hh hn


end Corner.ShellPerturb
