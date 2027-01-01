module
public import Resonant.MeanZoom.ExcessLimit

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

lemma Sheet.rate (J : Sheet v d S D R) (hv : Calibrated v)
    (B : ℝ) (ho : Orders M θ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, Member (d.mean p) B M θ h u → ProfileSign (d.mean p) D u →
      SupLE (d.mean p) (u-baseR d D R p h) (C*h^(1+m₀ M θ)) := by
  by_contra! hfail
  have bad (n : ℕ) :
      ∃ t ∈ Ioo (0:ℝ) ((n:ℝ)+1)⁻¹, ∃ p ∈ S, ∃ f, Member (d.mean p) B M θ t f ∧ ProfileSign (d.mean p) D f ∧
        ∃ c > 0, c*t^(1+m₀ M θ) ≤ ((n:ℝ)+1)⁻¹ ∧
        ∃ b ∈ d.closed, |c*(f-baseR d D R p t) b| = 1 ∧ ∀ z ∈ d.closed, |c*(f-baseR d D R p t) z| ≤ 1 := by
    have hc : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨t,⟨p,hp,f,hf,hs,he⟩,hr,ht⟩ := ((hfail _ hc).and_eventually
      (J.smooth.and (eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (inv_pos.mpr hc))))).exists
    refine ⟨t,⟨hf.1.1,ht⟩,p,hp,f,hf,hs,?_⟩
    unfold SupLE at he
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    exact normalized_peak (d := d.mean p) (J.geom hp) (Nonlinear.sub_classical hf.1.2.1 (hr _ hp).1) hx
      (Real.rpow_pos_of_pos hf.1.1 _) hc hx'
  choose h hh P hp A hm hs c hc hr b hb he hmax using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) U (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mono_left hu
  have H : Excess U d S D R B M θ h c P A b := by
    refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => (hh i).1⟩,
      Eventually.of_forall hp,Eventually.of_forall hm,Eventually.of_forall hs,Eventually.of_forall hc,
      Eventually.of_forall fun i => ⟨hb i,he i,hmax i⟩,?_⟩
    · exact squeeze_zero (fun i => (hh i).1.le) (fun i => (hh i).2.le) h0
    · exact squeeze_zero (fun i => mul_nonneg (hc i).le (Real.rpow_nonneg (hh i).1.le _)) hr h0
  exact no_excess H J hv ho



lemma Collection.automatic (T : Collection v d S R) (hv : Calibrated v) (B : ℝ) (ho : Orders M θ) :
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e ∈ data d S, ∀ u, Member e B M θ t u →
      (∃! D, Label e D ∧ ProfileSign e D u) ∧
      ∀ D, Label e D → ProfileSign e D u → SupLE e (u-R e D t) (C*t^(1+m₀ M θ)) := by
  have hd := T.base
  let L := {D : Set (E N) // Label d D}
  let : Finite L := (labels_finite hd).to_subtype
  let : Nonempty L := ⟨⟨∅,empty_subset _,fun _ h => False.elim h⟩⟩
  choose c hc ht using fun D : L => Sheet.rate ⟨T,D.2⟩ hv B ho
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨C,(hc (Classical.arbitrary L)).trans_le (hC _),?_⟩
  filter_upwards [recover_label hd T.pool B ho,eventually_all.mpr ht] with t hl hb
  rintro _ ⟨p,hp,rfl⟩ u hm
  refine ⟨hl p hp u hm,fun D hD hs x hx => ?_⟩
  exact (hb ⟨D,hD⟩ p hp u hm hs x hx).trans (mul_le_mul_of_nonneg_right (hC _)
    (Real.rpow_nonneg hm.1.1.le _))



end Corner.MeanZoom
