module
public import Resonant.Roam.ExcessLimit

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

lemma Sheet.rate (J : Sheet v S R) (hv : Calibrated v)
    (B : ℝ) (ho : Orders M θ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ u, Member d B M θ h u → ProfileSign d D u →
      SupLE d (u-R d D h) (C*h^(1+m₀ M θ)) := by
  by_contra! hfail
  have bad (n : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((n:ℝ)+1)⁻¹, ∃ d ∈ S, ∃ D, Label d D ∧ ∃ f, Member d B M θ t f ∧ ProfileSign d D f ∧
        ∃ c > 0, c*t^(1+m₀ M θ) ≤ ((n:ℝ)+1)⁻¹ ∧
        ∃ b ∈ d.closed, |c*(f-R d D t) b| = 1 ∧ ∀ z ∈ d.closed, |c*(f-R d D t) z| ≤ 1 := by
    have hc : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨t,⟨d,hp,D,hD,f,hf,hs,he⟩,hr,ht⟩ := ((hfail _ hc).and_eventually
      (J.smooth.and (eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (inv_pos.mpr hc))))).exists
    refine ⟨t,⟨hf.1.1,ht⟩,d,hp,D,hD,f,hf,hs,?_⟩
    unfold SupLE at he
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    exact normalized_peak (d := d) (J.geom hp) (Nonlinear.sub_classical hf.1.2.1 (hr _ hp _ hD).1) hx
      (Real.rpow_pos_of_pos hf.1.1 _) hc hx'
  choose h hh P hp Λ hl A hm hs c hc hr b hb he hmax using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨σ,hσ,d,H₀⟩ := flow J.book.smooth hp
  have hu : Tendsto σ U atTop := hσ.tendsto_atTop.mono_left (Ultrafilter.of_le _)
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have H : Excess U S (Λ ∘ σ) R B M θ (h ∘ σ) (c ∘ σ) (P ∘ σ) (A ∘ σ) (b ∘ σ) := by
    refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => (hh (σ i)).1⟩,
      Eventually.of_forall fun i => ⟨hp (σ i),hl (σ i)⟩,Eventually.of_forall fun i => hm (σ i),
      Eventually.of_forall fun i => hs (σ i),Eventually.of_forall fun i => hc (σ i),
      Eventually.of_forall fun i => ⟨hb (σ i),he (σ i),hmax (σ i)⟩,?_⟩
    · exact (squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0).comp hu
    · exact (squeeze_zero (fun i => mul_nonneg (hc i).le (Real.rpow_nonneg (hh i).1.le _))
        hr h0).comp hu
  exact no_excess H₀ H J hv ho

theorem Sheet.automatic (J : Sheet v S R) (B : ℝ) (ho : Orders M θ) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ u, Member d B M θ t u →
      (∃! D, Label d D ∧ ProfileSign d D u) ∧
      ∀ D, Label d D → ProfileSign d D u → SupLE d (u-R d D t) (C*t^(1+m₀ M θ)) := by
  obtain ⟨C,hC,h⟩ := J.rate J.book.normal B ho
  refine ⟨C,hC,?_⟩
  filter_upwards [h,recover_label J.book.smooth B ho] with t ht hl d hd u hm
  exact ⟨hl _ hd _ hm,fun _ hD hs => ht _ hd _ hD _ hm hs⟩

end Corner.Roam
