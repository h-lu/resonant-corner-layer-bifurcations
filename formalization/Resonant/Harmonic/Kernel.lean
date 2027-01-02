module
public import Resonant.Harmonic.Positive

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

lemma Fixed.orbit (hf : Fixed w p) (hx : inner ℝ w x = 0) (hy : inner ℝ w y = 0)
    (he : ‖x‖ = ‖y‖) : p x = p y := by
  let g := (Submodule.span ℝ ({x-y} : Set (E N)))ᗮ.reflection
  have hg : g w = w := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,
      hx,hy,sub_zero]
  exact (hf g hg x).symm.trans (congrArg p (Submodule.reflection_sub he))

lemma Solid.at_zero (hp : Solid (l+1) p) : p 0 = 0 := by simpa using hp.scale 0 (0:E N)

lemma Solid.signed (hp : Solid (l+1) p) (hf : Fixed w p)
    (hx : inner ℝ w x = 0) (hy : inner ℝ w y = 0) : 0 ≤ p x * p y := by
  by_cases h₁ : x = 0
  · simp [h₁,hp.at_zero]
  by_cases h₂ : y = 0
  · simp [h₂,hp.at_zero]
  have hu : inner ℝ w (direction x) = 0 := by rw [direction,real_inner_smul_right,hx,mul_zero]
  have hv : inner ℝ w (direction y) = 0 := by rw [direction,real_inner_smul_right,hy,mul_zero]
  have he := hf.orbit hu hv ((unit_iff.mp (direction_mem h₁)).trans (unit_iff.mp (direction_mem h₂)).symm)
  rw [(hp.decompose h₁).eq_of_nhds,(hp.decompose h₂).eq_of_nhds,angle,angle,he,
    mul_mul_mul_comm,power,power]
  exact mul_nonneg (by positivity) (mul_self_nonneg _)

lemma Fixed.kernel (hf : Fixed w p) (hN : 2 ≤ N) (hp : Solid (l+1) p)
    (hw : w ∈ sphere N) (hd : D p w = 0) : p = 0 := by
  have ht (x : E N) : ∃ z, inner ℝ w z = 0 ∧ p x = p z := by
    refine ⟨x + (-inner ℝ w x) • w,?_,?_⟩
    · rw [inner_add_right,real_inner_smul_right,show inner ℝ w w = 1 from axis_unit hw,
        mul_one,add_neg_cancel]
    exact (Zoom.along_zero hp.reg (fun y => congrFun hd y) x _).symm
  apply hp.identify hN
  intro x hx
  by_contra hn
  have hpos : ∀ y, 0 ≤ (p * (fun _ => p x) : Field N) y := by
    intro y
    obtain ⟨a,ha,h₁⟩ := ht x
    obtain ⟨b,hb,h₂⟩ := ht y
    rw [Pi.mul_apply,h₁,h₂]
    exact hp.signed hf hb ha
  apply (hp.orthogonal (Solid.cst (p x)) hN (by omega)).not_gt
  refine homogeneous_positive (l := l+1) hN (hp.reg.continuous.mul continuous_const) ?_
    hpos hx (mul_self_pos.mpr hn)
  intro t _ y
  simp only [Pi.mul_apply,hp.scale,mul_assoc]

end Corner.Harmonic
