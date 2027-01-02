module
public import Resonant.Mobile.Maximum

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
open Physical Outside Locality Nonlinear Folds Reduce
variable {B B' : Base N} {F G : Family N} {C M : ℝ}

def Chosen (d : Data N) (U : Family N) (h : ℝ) (δ : Line) (f : Field N) :=
  f = U h ∨ Solves d h f ∧ SupLE d (f - U h) (h*|δ h|)

lemma representative (hu : ComparisonField d D F h (δ h) u) :
    ∃ f, Chosen d F h δ f ∧ Same d u f := by
  rcases hu with h|⟨h,_,h'⟩
  · exact ⟨_,Or.inl rfl,h⟩
  exact ⟨u,Or.inr ⟨h,h'⟩,fun _ _ => rfl⟩

lemma Chosen.reg (hu : Chosen d F h δ u) (hd : Geometry d) (hr : RegularReferenceAt d F h) :
    ClassicalField d u ∧ ∃ g, Smooth d.closed g ∧ Same d u g := by
  rcases hu with rfl|⟨hs,_⟩
  · have he : Smooth d.closed (F h) :=
      fun x hx => (hr.2 _ hx).comp (f := fun z => (h,z)) x (contDiffAt_const.prodMk contDiffAt_id)
    exact ⟨⟨fun _ hx => (he _ hx).of_le (by simp),hr.1⟩,_,he,fun _ _ => rfl⟩
  exact ⟨hs.2.1,Zoom.smooth_solution hd hs⟩

lemma Chosen.close (hu : Chosen d F h δ (G h)) (hh : 0 < h) (hx : x ∈ d.closed) :
    |Z d G h x - Z d F h x| ≤ 2 * |δ h| := by
  have he : |(G h - F h) x| ≤ h*|δ h| := by
    rcases hu with hu | ⟨_,hs⟩
    · rw [hu,sub_self,Pi.zero_apply,abs_zero]; positivity
    exact hs x hx
  rw [Z,Z,← sub_div,← mul_sub,sub_sub_sub_cancel_right,abs_div,abs_mul,
    abs_of_pos two_pos,abs_of_pos hh,div_le_iff₀ hh,mul_assoc,mul_comm |δ h|]
  exact mul_le_mul_of_nonneg_left he two_pos.le

lemma flat_two (hd : Flat δ) (K : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), 2*|δ h| ≤ h^K := by
  obtain ⟨C,hC,hb⟩ := hd (max K 1 + 1) (by positivity)
  filter_upwards [hb,small_product (2*C) one_pos,Ioo_mem_nhdsGT one_pos] with h hi ht hh
  refine (mul_le_mul_of_nonneg_left hi two_pos.le).trans ?_
  rw [Real.rpow_add_one hh.1.ne',← mul_assoc,← mul_assoc,mul_right_comm]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.1.le (max K 1)) ht).trans
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le (le_max_left ..))

lemma Chosen.lower (hu : Chosen d F h δ (G h)) (hd : Geometry d)
    (hr : RegularReferenceAt d F h) (hh : 0 < h) (hc : 0 < c) (hC : 0 < C)
    (he : ∀ x ∈ d.closed, c * weight d h x - C ≤ Z d F h x) (hδ : 2*|δ h| ≤ 1) :
    Counting.Lower d G c (C+1) h := by
  refine ⟨hd,hh,hc,by positivity,?_,?_⟩
  · exact continuousOn_const.mul ((classical_cont (hu.reg hd hr).1).sub
      (fun x hx => (hd.mean_smooth x hx).continuousAt.continuousWithinAt)) |>.div_const h
  intro x hx
  linarith [he _ hx,(abs_le.mp (hu.close hh hx)).1]


end Corner.Mobile
