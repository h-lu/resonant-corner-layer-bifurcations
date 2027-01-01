module
public import Resonant.Zoom.SlotLimit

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



lemma Tight.control (H : Tight U d R ρ h A) (hd : Geometry d) (hR : Reference v d D' R)
    (ha : ∀ᶠ i in U, a i ∈ d.surface) (hr : ∀ᶠ i in U, |r i| < d.r₀) (n : ℕ) :
    Limited U (fun i => (h i^(1+ρ-n))⁻¹ *
      covNorm d (restrict d (error R A h i) (r i)) n (a i)) := by
  obtain ⟨y,hy,ht⟩ := cluster hd.2.2.2.2.2.1 ha
  obtain ⟨s,hs,hu⟩ := cluster (U := U) (a := r) (isCompact_Icc (a := -d.r₀) (b := d.r₀))
    (hr.mono fun _ hi => abs_le.mp hi.le)
  let b := fun i => d.atR (a i) (r i)
  have W : Window U d b h := tube_window hd H.small ht hy hu (abs_le.mpr hs)
  have V : View U d a (fun i => length (h i) (wt d b h i)) y := ⟨ha,ht,hy,W.inner.small⟩
  have hp : ∀ᶠ i in U, 0 < wt d b h i := W.pos.mono fun _ hi =>
    zero_lt_one.trans_le (weight_ge _ _ hi)
  have hc : ∀ᶠ i in U, 0 < factor ρ n (h i) (wt d b h i) := by
    filter_upwards [hp,W.pos] with i hi hh
    unfold factor; positivity
  obtain ⟨C,hC⟩ := V.offset_norm hd hu hc (H.inner_jets W hR n) n
  refine ⟨C,?_⟩
  filter_upwards [hp,W.pos,hC] with i hi hh hC
  rwa [factor_cancel hh hi] at hC

lemma strip_rate (hd : Geometry d) (hR : Reference v d D' R) (hρ : 0 < ρ) (n : ℕ) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, Solves d t u →
      SupLE d (u - R t) (t^(1+ρ)) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (restrict d (u-R t) r) n y ≤ C*t^(1+ρ-n) := by
  by_contra! hf
  have bad (k : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((k:ℝ)+1)⁻¹, ∃ f, Solves d t f ∧ SupLE d (f-R t) (t^(1+ρ)) ∧
        ∃ a ∈ d.surface, ∃ r : ℝ, |r| < d.r₀ ∧
          ((k:ℝ)+1)*t^(1+ρ-n) < covNorm d (restrict d (f-R t) r) n a := by
    obtain ⟨t,⟨u,hs,hc,he⟩,ht⟩ :=
      ((hf (k+1) (by positivity)).and_eventually (Ioo_mem_nhdsGT (by positivity :
        (0:ℝ) < ((k:ℝ)+1)⁻¹))).exists
    exact ⟨t,ht,u,hs,hc,he⟩
  choose h hh A hs hc a ha r hr he using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).mono_left hu
  have h0 : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) U (𝓝 0) := hn.inv_tendsto_atTop
  have H : Tight U d R ρ h A := ⟨tendsto_nhdsWithin_iff.mpr
      ⟨squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0,
        Eventually.of_forall fun i => (hh i).1⟩,hρ,Eventually.of_forall hs,Eventually.of_forall hc⟩
  obtain ⟨C,hC⟩ := H.control hd hR (Eventually.of_forall ha) (Eventually.of_forall hr) n
  obtain ⟨i,hi,hk⟩ := (hC.and (hn.eventually (eventually_ge_atTop C))).exists
  have hl := (le_abs_self _).trans hi
  dsimp only at hl
  rw [← div_eq_inv_mul,div_le_iff₀ (Real.rpow_pos_of_pos (hh i).1 _)] at hl
  exact (he i).not_ge (hl.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (hh i).1.le _)))

lemma m_pos (ho : Orders M θ) : 0 < m₀ M θ :=
  mul_pos (sub_pos.mpr ho.2.2) (by have := ho.1; exact_mod_cast (by omega : 0 < M))



lemma strip_bounds (hd : Geometry d) (hv : Calibrated v) (hD : Label d D')
    (hR : Reference v d D' R) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, Solves d t u →
      SupLE d (u - R t) (t^(1+m₀ M θ)) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ → ∀ j ≤ M,
        covNorm d (traceError d u r) j y ≤ B*t^(1-θ*j) := by
  suffices hb : ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : Fin (M+1),
      ∀ u, Solves d t u → SupLE d (u - R t) (t^(1+m₀ M θ)) → ∀ y ∈ d.surface,
        ∀ r : ℝ, |r| < d.r₀ → covNorm d (traceError d u r) j y ≤ B*t^(1-θ*j.val) by
    filter_upwards [hb] with B hb
    filter_upwards [hb] with t ht f hf hc z hz r hr j hj
    exact ht ⟨j,Nat.lt_succ_of_le hj⟩ f hf hc z hz r hr
  simp_rw [eventually_all]
  intro j
  obtain ⟨C,hC,hb⟩ := strip_rate hd hR (m_pos ho) j
  obtain ⟨D,hD',he⟩ := ref_trace_bound hd hv hD hR j
  filter_upwards [eventually_ge_atTop (C+D)] with B hB
  filter_upwards [hb,he,smoothN hR.1,Ioo_mem_nhdsGT one_pos] with t ht he hs hp f hf hc z hz r hr
  have h1 := trace_around hd hz hr (interior_smooth hd hf)
  have h2 := trace_around hd hz hr (f := R t) (fun _ hx => hs.2 _ (subset_closure hx))
  have h3 := ht f hf hc z hz r hr
  rw [restrict_sub] at h3
  refine (cov_triangle hd hz h1 h2 j).trans ((add_le_add h3 (he z hz r hr)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hp.1.le _))
  rw [add_mul]
  have hj : (j.val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  apply add_le_add (mul_le_mul_of_nonneg_left _ hC.le) (mul_le_mul_of_nonneg_left _ hD'.le)
  · apply Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2.le
    unfold m₀
    linarith [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ho.2.2.le)]
  · have hθ := ho.2.1
    simpa using Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2.le
      (show 1-θ*j.val ≤ (1:ℝ) from sub_le_self _ (by positivity))

end Corner.Zoom

