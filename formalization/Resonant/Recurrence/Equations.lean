module
public import Resonant.Recurrence.Peak

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


open Crossing Isolate RankOne
variable {q ξ y₀ w₀ p₀ : X B}

def profile (h : ℝ) (u : X B) := (2/h) • (u-mean B)

lemma exact_identity (hh : 0 < h) (hg : ClassicalField B.d φ) (hv : ClassicalField B.d (V h))
    (hx : x ∈ B.d.closed) (he : F (B.d.mean g) h (lift V h φ) x = 0) :
    P B.d h (V h) φ x = - (residual B.d V h x -
      (2/h)*(V h x-B.d.p x)*(h⁻¹*(g x-B.d.p x)) + (φ x-h⁻¹*(g x-B.d.p x))^2) := by
  have heq : F (B.d.mean g) h (lift V h φ) x = F B.d h (lift V h φ) x +
      ((lift V h φ x-g x)^2-(lift V h φ x-B.d.p x)^2) := by
    simp only [F,Data.mean]
    ring
  rw [heq,lift_identity hh hv hg hx] at he
  simp only [lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  field_simp
  linarith only [he]

lemma solution_acts (hv : At B V h) (hg : Smooth B.d.closed g) (hf : Solves (B.d.mean g) h f)
    (hw : Realizes B (Reduce.diff V h f) w) (hr : q = h⁻¹ • (restricted B hg - mean B)) :
    Acts h hv.spectrum.base w (-(err B V h - profile h hv.spectrum.base*q + (w-q)^2)) := by
  have hc : ClassicalField B.d (Reduce.diff V h f) :=
    smul_field (sub_classical (d := B.d) hf.2.1 hv.field) _
  apply Acts.of_classical hv.pos hc hv.spectrum.base_eq hw
  intro x hx
  rw [hr]
  simp only [profile,ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,
    mean_apply,restricted_apply,← hv.spectrum.base_eq,← hw x,← res_real hv x]
  exact exact_identity hv.pos hc hv.field x.2 (by rw [lift_diff _ hv.pos]; exact hf.2.2 _ hx)

lemma kernel_acts (hh : 0 < h) (hn : ¬ (linear h u z).IsInvertible)
    (hw : u = w₀+h • w) (hz : z = mean B+h • q) :
    ∃ ξ, ‖ξ‖ = 1 ∧ Acts h w₀ ξ (-((2:ℝ) • ((w-q)*ξ))) := by
  have he : linear h u z = L (h^3) (w₀+h • (w-q)) := by
    rw [linear,hw,hz,L,Folds.V,smul_sub h w q,show w₀+h • w-(mean B+h • q) =
      w₀+(h • w-h • q)-mean B by abel]
  rw [he] at hn
  obtain ⟨hf,hi⟩ := L_fredholm (pow_pos hh 3) (w₀+h • (w-q))
  have hk := mt (injective_inv hf hi) hn
  push Not at hk
  obtain ⟨ξ,hξ,hne⟩ := hk
  have h₁ : Acts h (w₀+h • (w-q)) (normal ξ) 0 := by
    rw [Acts,normal,map_smul,hξ,map_zero,smul_zero,smul_zero]
  exact ⟨_,normal_one hne,by simpa only [zero_sub] using h₁.unshift⟩

lemma project (hl : LineAt h p₀ b v r) (hp : p₀ = pot (h^3) u)
    (he : Acts h u w (-z)) :
    w - pair B v w • v = -(right h p₀ b v z) ∧ b*pair B v w + pair B v z = 0 := by
  have hi := hl.mode hp
  have hk := hi.symm he hl.time
  rw [map_smul,smul_apply,smul_eq_mul,map_neg] at hk
  refine ⟨?_,by rw [hk,neg_add_cancel]⟩
  rw [← map_neg]
  apply hl.identify hp (residual_orth hl.unit w)
  have ht := he.sub (hi.smul (pair B v w))
  rw [smul_smul,mul_comm _ b,hk,← map_neg] at ht
  exact ht

end Corner.Recurrence
