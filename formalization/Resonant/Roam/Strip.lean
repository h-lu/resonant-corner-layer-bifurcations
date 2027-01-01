module
public import Resonant.Roam.Interior

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

lemma Tight.control (H₀ : Flow U P d) (H : Tight U S Λ R ρ h P A) (J : Sheet v S R)
    (ha : ∀ᶠ i in U, a i ∈ (P i).surface) (hr : ∀ᶠ i in U, |r i| < (P i).r₀) (n : ℕ) :
    Limited U (fun i => (h i^(1+ρ-n))⁻¹ *
      covNorm (P i) (restrict (P i) (diffR R P Λ A h i) (r i)) n (a i)) := by
  obtain ⟨y,hy,ht⟩ := H₀.surface ha
  have hl : Limited U r := by
    obtain ⟨C,hC⟩ := limited H₀.radius
    exact ⟨C,(hr.and hC).mono fun i hi =>
      hi.1.le.trans ((le_abs_self _).trans hi.2)⟩
  obtain ⟨s,hu⟩ := hl.limit
  have hs := le_of_tendsto_of_tendsto hu.abs H₀.radius (hr.mono fun _ hi => hi.le)
  let b := fun i => (P i).atR (a i) (r i)
  have W : Window U P b h := (show View U P d a h y from ⟨H₀,ha,ht,hy,H.small⟩).tube_window hu hs
  have V : View U P d a (fun i => length (h i) (wt P b h i)) y := ⟨H₀,ha,ht,hy,W.inner.small⟩
  have hp : ∀ᶠ i in U, 0 < wt P b h i := W.pos.mono fun _ hi =>
    zero_lt_one.trans_le (weight_ge _ _ hi)
  have hc : ∀ᶠ i in U, 0 < factor ρ n (h i) (wt P b h i) := by
    filter_upwards [hp,W.pos] with i hi hh
    unfold factor; positivity
  obtain ⟨C,hC⟩ := V.offset_norm hu hc (H.inner_jets W J n) n
  refine ⟨C,?_⟩
  filter_upwards [hp,W.pos,hC] with i hi hh hC
  rwa [factor_cancel hh hi] at hC

lemma Sheet.strip_rate (J : Sheet v S R) (hρ : 0 < ρ) (n : ℕ) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ u, Solves d t u →
      SupLE d (u - R d D t) (t^(1+ρ)) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
      covNorm d (restrict d (u-R d D t) r) n y ≤ C*t^(1+ρ-n) := by
  by_contra! hf
  have bad (k : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((k:ℝ)+1)⁻¹, ∃ d ∈ S, ∃ D, Label d D ∧ ∃ f, Solves d t f ∧ SupLE d (f-R d D t) (t^(1+ρ)) ∧
        ∃ a ∈ d.surface, ∃ r : ℝ, |r| < d.r₀ ∧
          ((k:ℝ)+1)*t^(1+ρ-n) < covNorm d (restrict d (f-R d D t) r) n a := by
    obtain ⟨t,⟨d,hp,D,hD,u,hs,hc,he⟩,ht⟩ :=
      ((hf (k+1) (by positivity)).and_eventually (Ioo_mem_nhdsGT (by positivity :
        (0:ℝ) < ((k:ℝ)+1)⁻¹))).exists
    exact ⟨t,ht,d,hp,D,hD,u,hs,hc,he⟩
  choose h hh P hp Λ hl A hs hc a ha r hr he using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨σ,hσ,d,H₀⟩ := flow J.book.smooth hp
  have hu : Tendsto σ U atTop := hσ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have hn := tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have H : Tight U S (Λ ∘ σ) R ρ (h ∘ σ) (P ∘ σ) (A ∘ σ) := ⟨tendsto_nhdsWithin_iff.mpr
      ⟨(squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0).comp hu,
        Eventually.of_forall fun i => (hh (σ i)).1⟩,hρ,
      Eventually.of_forall fun i => ⟨hp (σ i),hl (σ i)⟩,
      Eventually.of_forall fun i => hs (σ i),Eventually.of_forall fun i => hc (σ i)⟩
  obtain ⟨C,hC⟩ := H.control H₀ J (a := a ∘ σ) (r := r ∘ σ)
    (Eventually.of_forall fun i => ha (σ i)) (Eventually.of_forall fun i => hr (σ i)) n
  obtain ⟨i,hi,hk⟩ := (hC.and ((hn.comp hu).eventually (eventually_ge_atTop C))).exists
  have hl := (le_abs_self _).trans hi
  dsimp only [Function.comp_apply] at hl
  rw [← div_eq_inv_mul,div_le_iff₀ (Real.rpow_pos_of_pos (hh (σ i)).1 _)] at hl
  exact (he (σ i)).not_ge (hl.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (hh (σ i)).1.le _)))

end Corner.Roam
