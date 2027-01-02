module
public import Resonant.Counting.Energy
public import Resonant.Counting.Volume

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

lemma Lower.core_mass (s : Lower d U c C h) (ha : a ≤ 1) (hm : Mode d h (U h) a φ)
    (hA : 2*(C+1) ≤ c*A) (hu : core d A h ⊆ d.Ω) :
    1/2 ≤ ∫ x in core d A h, φ x^2 := by
  refine s.mass ha hm (compact_core s.geom).measurableSet hu (fun x hx hx' => ?_)
  refine hA.trans (mul_le_mul_of_nonneg_left ?_ s.small.le)
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  rw [le_div_iff₀ s.pos]
  exact le_of_not_ge fun he => hx' ⟨subset_closure hx,he⟩

lemma Lower.local_grad (s : Lower d U c C h) (ha : a ≤ 1) (hm : Mode d h (U h) a φ)
    (hr : r^2 * (C+1) ≤ 1/8) :
    (r*h)^2 * (∫ x in d.Ω, ‖gradient φ x‖^2) ≤ 1/8 := by
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (s.estimates ha hm).1 (sq_nonneg _)).trans hr

lemma local_parameters (hc : 0 < c) (hC : 0 < C) :
    ∃ A > 0, 2*(C+1) ≤ c*A ∧ ∃ r > 0, r^2*(C+1) ≤ 1/8 := by
  refine ⟨2*(C+1)/c,by positivity,by rw [mul_div_cancel₀ _ hc.ne'],
    Real.sqrt (1/8/(C+1)),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma inside (hd : Geometry d) (hA : 0 < A) (hr : 0 < r) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), volume.real (core d A h) ≤ K*h ∧
      core d A h ⊆ d.Ω ∧ ∀ x ∈ core d A h, closedBall x (r*h) ⊆ d.Ω := by
  obtain ⟨K,hK,s,hs,hb⟩ := core_estimate hd hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,Ioo_mem_nhdsGT (div_pos hs hr)] with h ht hh
  refine ⟨ht.1,fun x hx => ht.2 x hx (mem_closedBall_self hs.le),fun x hx => ?_⟩
  exact (closedBall_subset_closedBall (by linarith [(lt_div_iff₀ hr).mp hh.2])).trans (ht.2 _ hx)

end Corner.Counting
