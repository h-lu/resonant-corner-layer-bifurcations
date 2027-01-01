module
public import Resonant.MeanZoom.InnerScale

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c t : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


lemma Tight.control (H : Tight U d S D R ρ h P A) (J : Sheet v d S D R)
    (ha : ∀ᶠ i in U, a i ∈ d.surface) (hr : ∀ᶠ i in U, |r i| < d.r₀) (n : ℕ) :
    Limited U (fun i => (h i^(1+ρ-n))⁻¹ *
      covNorm d (restrict d (diffR d D R P A h i) (r i)) n (a i)) := by
  have hd := J.base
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
  obtain ⟨C,hC⟩ := V.offset_norm hd hu hc (H.inner_jets W J n) n
  refine ⟨C,?_⟩
  filter_upwards [hp,W.pos,hC] with i hi hh hC
  rwa [factor_cancel hh hi] at hC

lemma Sheet.strip_rate (J : Sheet v d S D R) (hρ : 0 < ρ) (n : ℕ) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, Solves (d.mean p) t u →
      SupLE d (u - baseR d D R p t) (t^(1+ρ)) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (restrict d (u-baseR d D R p t) r) n y ≤ C*t^(1+ρ-n) := by
  by_contra! hf
  have bad (k : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((k:ℝ)+1)⁻¹, ∃ p ∈ S, ∃ f, Solves (d.mean p) t f ∧ SupLE d (f-baseR d D R p t) (t^(1+ρ)) ∧
        ∃ a ∈ d.surface, ∃ r : ℝ, |r| < d.r₀ ∧
          ((k:ℝ)+1)*t^(1+ρ-n) < covNorm d (restrict d (f-baseR d D R p t) r) n a := by
    obtain ⟨t,⟨p,hp,u,hs,hc,he⟩,ht⟩ :=
      ((hf (k+1) (by positivity)).and_eventually (Ioo_mem_nhdsGT (by positivity :
        (0:ℝ) < ((k:ℝ)+1)⁻¹))).exists
    exact ⟨t,ht,p,hp,u,hs,hc,he⟩
  choose h hh P hp A hs hc a ha r hr he using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hn := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).mono_left hu
  have h0 : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) U (𝓝 0) := hn.inv_tendsto_atTop
  have H : Tight U d S D R ρ h P A := ⟨tendsto_nhdsWithin_iff.mpr
      ⟨squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0,
        Eventually.of_forall fun i => (hh i).1⟩,hρ,Eventually.of_forall hp,Eventually.of_forall hs,Eventually.of_forall hc⟩
  obtain ⟨C,hC⟩ := H.control J (Eventually.of_forall ha) (Eventually.of_forall hr) n
  obtain ⟨i,hi,hk⟩ := (hC.and (hn.eventually (eventually_ge_atTop C))).exists
  have hl := (le_abs_self _).trans hi
  dsimp only at hl
  rw [← div_eq_inv_mul,div_le_iff₀ (Real.rpow_pos_of_pos (hh i).1 _)] at hl
  exact (he i).not_ge (hl.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (hh i).1.le _)))



end Corner.MeanZoom
