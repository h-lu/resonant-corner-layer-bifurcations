module
public import Resonant.Zoom.Strip

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



open Nonlinear

lemma neumann_approx (hd : Geometry d) (hC : 0 < C) :
    ∃ f : Field N, ClassicalField d f ∧ ∀ x ∈ d.closed, |f x-d.m x| ≤ C := by
  obtain ⟨K,hK⟩ := hd.compact.exists_bound_of_continuousOn (Barriers.gap_cont hd)
  let g := d.p + rounded (C/2) d.q
  have hg : Smooth d.closed g := fun z hz =>
    (hd.mean_smooth _ hz).add ((contDiffAt_const.add ((hd.gap_smooth _ hz).pow 2)).sqrt
      (by dsimp; positivity))
  let η := (C/2)/(|K|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨f,hf,hf',_⟩ := corrected hd hg hη
  refine ⟨f,hf,fun x hx => ?_⟩
  have hq : |d.q x| ≤ |K|+1 :=
    (Real.norm_eq_abs _).symm.le.trans ((hK x hx).trans (by linarith [le_abs_self K]))
  have he : |f x-g x| ≤ C/2 := (hf' _).trans ((mul_le_mul_of_nonneg_left hq hη.le).trans_eq
    (div_mul_cancel₀ _ (by positivity)))
  simp only [g,Pi.add_apply] at he
  unfold Data.m
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he,rounded.abs_le (C/2) d.q x,
    rounded.upper (half_pos hC) d.q x]

lemma peak_algebra {a b q δ y : ℝ} (hp : 0 < δ) (hq : 0 ≤ q)
    (ha : -δ ≤ a) (hb : |b-q| ≤ δ) (hy : |y| ≤ δ^2)
    (he : (a-b)*(a^2-q^2-y) ≤ 0) : |a-b| ≤ 4*δ := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  obtain ⟨hy',hy''⟩ := abs_le.mp hy
  rw [abs_le]
  constructor
  · by_contra! h
    have hh : |a|+δ < q := by
      rcases le_total 0 a with h'|h'
      · rw [abs_of_nonneg h']; linarith
      · rw [abs_of_nonpos h']; linarith
    have hq' := pow_lt_pow_left₀ hh (by positivity) (by decide : 2 ≠ 0)
    exact he.not_gt (mul_pos_of_neg_of_neg (by linarith) (by
      nlinarith [sq_abs a,abs_nonneg a]))
  · by_contra! h
    have hh : q+δ < a := by linarith
    have ha' := pow_lt_pow_left₀ hh (by positivity) (by decide : 2 ≠ 0)
    exact he.not_gt (mul_pos (by linarith) (by nlinarith))

lemma ref_outer_data (hd : Geometry d) (hR : Reference v d D' R) (hf : ClassicalField d f)
    (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, -C ≤ R t x-d.p x ∧
      |t^2*residual d R t x+t^3*Lap f x| ≤ C^2 := by
  obtain ⟨m,hm,D,hD,hZ⟩ := hR.2.2.1
  obtain ⟨K,hK⟩ := hd.compact.exists_bound_of_continuousOn (lap_cont hf.1)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), D*t < C ∧ t^2+t^3*|K| < C^2 := by
    have ha : Continuous (fun t : ℝ => D*t) := by fun_prop
    have hb : Continuous (fun t : ℝ => t^2+t^3*|K|) := by fun_prop
    exact (ha.continuousAt.eventually (Iio_mem_nhds (by simpa))).and
      (hb.continuousAt.eventually (Iio_mem_nhds (by simpa using pow_pos hC 2)))
  filter_upwards [hZ,residual_value hR.2.1 0,eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hs] with t hz hr hp ht x hx
  have hh : 0 < t := hp
  constructor
  · have he := (hz x hx).1
    rw [Z,le_div_iff₀ hh] at he
    nlinarith [mul_nonneg (mul_nonneg hm.le (zero_le_one.trans (weight_ge d x hh))) hh.le,ht.1]
  · have hk : |Lap f x| ≤ |K| := (Real.norm_eq_abs _).symm.le.trans
      ((hK x hx).trans (le_abs_self _))
    have hr' := hr _ hx
    rw [Real.rpow_zero] at hr'
    refine (abs_add_le _ _).trans (le_trans ?_ ht.2.le)
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hh _),abs_of_pos (pow_pos hh _)]
    exact add_le_add (mul_le_of_le_one_right (by positivity) hr')
      (mul_le_mul_of_nonneg_left hk (by positivity))



lemma ref_approaches (hd : Geometry d) (hR : Reference v d D' R) (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, |R t x-d.m x| ≤ C := by
  obtain ⟨f,hf,hf'⟩ := neumann_approx hd (show 0 < C/5 by positivity)
  filter_upwards [ref_outer_data hd hR hf (show 0 < C/5 by positivity),smoothN hR.1,
    eventually_mem_nhdsWithin] with t ht hr hp x hx
  have hh : 0 < t := hp
  have hw := sub_classical hr.1 hf
  obtain ⟨z,hz,hm⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩ (classical_cont hw).abs
  have hl := peak_product hd hz hw (fun _ h => hm h)
  have he : (R t z-d.p z - (f z-d.p z)) *
      ((R t z-d.p z)^2 - |d.q z|^2 -
        (t^2*residual d R t z + t^3*Lap f z)) ≤ 0 := by
    have h1 : (R t z-d.p z)^2 - |d.q z|^2 -
        (t^2*residual d R t z + t^3*Lap f z) = t^3*Lap (R t-f) z := by
      rw [residual,mul_div_cancel₀ _ (by positivity : t^2 ≠ 0),sq_abs,
        show Lap (R t-f) z = Lap (R t) z - Lap f z from
          (hr.1.1 z hz).laplacian_sub (hf.1 z hz),F]
      ring
    rw [h1,mul_left_comm,sub_sub_sub_cancel_right]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hh _).le hl
  have ho := peak_algebra (show 0 < C/5 by positivity) (abs_nonneg (d.q z))
    (ht z hz).1 (by rw [sub_sub]; exact hf' z hz) (ht z hz).2 he
  rw [sub_sub_sub_cancel_right] at ho
  have h1 : |R t x-f x| ≤ 4*(C/5) := (show |R t x-f x| ≤ |R t z-f z| from hm hx).trans ho
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h1,abs_le.mp (hf' x hx)]

lemma outside_gap (hd : Geometry d) : ∃ C > 0, ∀ x ∈ d.closed \ d.strip, C ≤ |d.q x| := by
  obtain ⟨T⟩ := collar hd
  let S := d.closed ∩ {x | d.r₀ ≤ infDist x d.surface}
  have hc : IsCompact S :=
    hd.compact.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hs : d.closed \ d.strip ⊆ S := by
    intro x hx
    refine ⟨hx.1,show d.r₀ ≤ infDist x d.surface from le_of_not_gt fun h => ?_⟩
    obtain ⟨_,_,_,hy,he,hr,_⟩ := T.local_info x (h.trans T.radius)
    exact hx.2 ⟨_,hy,_,abs_lt.mp (hr.trans_lt h),he⟩
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun _ hx => (h ▸ hs hx : _ ∈ (∅ : Set (E N))).elim⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h ((Barriers.gap_cont hd).mono inter_subset_left).abs
  refine ⟨|d.q x|,abs_pos.mpr fun he => ?_,fun y hy => hm (hs hy)⟩
  exact hd.tube.1.not_ge ((show d.r₀ ≤ infDist x d.surface from hx.2).trans_eq
    (infDist_zero_of_mem (show x ∈ d.surface from ⟨hx.1,he⟩)))

lemma outer_bound (hd : Geometry d) (hR : Reference v d D' R) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, SupLE d (u-R t) (t^(1+ρ)) →
      ∀ x ∈ d.closed \ d.strip, |u x-d.m x| ≤ |d.q x| / 2 := by
  obtain ⟨C,hC,hq⟩ := outside_gap hd
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  filter_upwards [ref_approaches hd hR (show 0 < C/4 by positivity),
    (small_power hh (show 0 < 1+ρ by positivity)).eventually
      (Iio_mem_nhds (show 0 < C/4 by positivity))] with t ht he u hu x hx
  have hl : |u x-R t x| ≤ C/4 := (hu x hx.1).trans (le_of_lt he)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hl,abs_le.mp (ht x hx.1),hq x hx]

end Corner.Zoom

