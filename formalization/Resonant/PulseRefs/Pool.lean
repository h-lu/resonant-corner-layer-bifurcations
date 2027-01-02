module
public import Resonant.MeanSpec.Uniform
public import Resonant.PulseMixed.Result

@[expose] public noncomputable section
namespace Corner.PulseRefs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Annulus PulseMatch
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {d : Data N} {x y z ν : E N} {D E' K : Set (E N)} {S Y : Set (Field N)}
  {v : Normal} {p : Pulses N} {u w : Controls} {U V F G : Family N} {φ ψ f g : Field N}
  {i j k n l m : ℕ} {a b c h r s t L γ ρ ε : ℝ} {χ χb : Line}
  {Λ : Refs N} {A : Jets N} {H : ℕ → ℝ}

def pool (p : Pulses N) (d : Data N) :=
  (fun u => d.p + (2:ℝ) • total p u) '' Pulse.cubeSet

lemma data_eq (d : Data N) (p : Pulses N) : wide p d = MeanZoom.data d (pool p d) := by
  rw [MeanZoom.data,pool,image_image]
  rfl

lemma compatible (hd : Geometry d) (hl : Label d D) (hr : ρ < d.r₀)
    (hf : PulseFamily d D U γ ρ Y p) (ht : Terms p) : MeanSpec.Compatible d (pool p d) := by
  rintro _ ⟨u,hu,rfl⟩
  have h₀ : Neumann d (total p u) := by
    simpa only [tail,prior,Finset.range_zero,Finset.sum_empty,sub_zero]
      using ht.tail_neumann hd hl hr hf hu 0
  rw [add_sub_cancel_left]
  intro x hx ν hn
  rw [fderiv_const_smul_field,Pi.smul_apply,smul_apply,h₀ x hx ν hn,smul_zero]

lemma fixed_bound (hd : Geometry d) (k : ℕ) :
    ∃ C > 0, ∀ j ≤ k, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j d.p x‖ ≤ C := by
  have he (j : Fin (k+1)) : ContinuousOn (iteratedFDeriv ℝ j.val d.p) d.closed :=
    fun x hx => ((hd.mean_smooth x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose c hc using fun j => hd.compact.exists_bound_of_continuousOn (he j)
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨|C|+1,by positivity,fun j hj x hx => ?_⟩
  exact (hc ⟨j,Nat.lt_succ_of_le hj⟩ x hx).trans ((hC _).trans (by linarith [le_abs_self C]))

lemma bounded (hd : Geometry d) (ht : Terms p) : BoundedDirections d (pool p d) := by
  constructor
  · rintro _ ⟨u,hu,rfl⟩ x hx
    exact (hd.mean_smooth x hx).add (contDiffAt_const.smul (ht.smooth hu).contDiffAt)
  intro k
  obtain ⟨C,hC,hb⟩ := fixed_bound hd k
  obtain ⟨D,hD,ht'⟩ := (ht.bounded d).2 k
  refine ⟨C+2*D,by positivity,?_⟩
  rintro _ ⟨u,hu,rfl⟩ j hj x hx
  have he := ht' _ ⟨u,hu,rfl⟩ j hj x hx
  simp only [final_mean,add_sub_cancel_left,sub_zero] at he
  have hs : ContDiffAt ℝ ∞ ((2:ℝ) • total p u) x :=
    contDiffAt_const.smul (ht.smooth hu).contDiffAt
  rw [sub_zero,iteratedFDeriv_add_apply ((hd.mean_smooth _ hx).of_le (by simp)) (hs.of_le (by simp))]
  apply (norm_add_le _ _).trans_lt
  rw [iteratedFDeriv_const_smul_apply ((ht.smooth hu).contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos two_pos]
  exact add_lt_add_of_le_of_lt (hb _ hj _ hx) (mul_lt_mul_of_pos_left he two_pos)


end Corner.PulseRefs
