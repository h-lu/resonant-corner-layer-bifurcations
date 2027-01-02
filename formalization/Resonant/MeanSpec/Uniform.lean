module
public import Resonant.MeanSpec.Comparison

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

open RankOne

def small : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩

lemma Setup.comparison (H : Setup v B S D Λ a) (hb : 0 < b) (hb' : b < B.d.r₀)
    (hd : Flat δ) (hL : 0 < L) (k : ℕ) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ q ∈ S, JetEq D (Lap p) (Lap q) →
      ∀ u w, ComparisonField (B.d.mean p) D (baseR B.d D Λ p) h (δ h) u →
      ComparisonField (B.d.mean q) D (baseR B.d D Λ q) h (δ h) w →
      LowClose (B.d.mean p) (B.d.mean q) h u w (a/2) (h^K) ∧
      CompareSimple (B.d.mean p) (B.d.mean q) (band B.d D b)
        (baseR B.d D Λ p) (baseR B.d D Λ q) u w h (a/2) L k (h^K) := by
  let A := fun h => {t : Field N × Field N × Field N × Field N |
    t.1 ∈ S ∧ t.2.1 ∈ S ∧ JetEq D (Lap t.1) (Lap t.2.1) ∧
    Chosen B.d D Λ δ h t.1 t.2.2.1 ∧ Chosen B.d D Λ δ h t.2.1 t.2.2.2}
  have H' : Bridge (across MeanSpec.small A) v B S D Λ a δ (fun p => p.2.1)
      (fun p => p.2.2.1) (fun p => p.2.2.2.1) (fun p => p.2.2.2.2) :=
    ⟨⟨H,hd,over_iff.mpr (Eventually.of_forall fun _ _ hi => hi.1),
      over_iff.mpr (Eventually.of_forall fun _ _ hi => hi.2.2.2.1)⟩,
    ⟨H,hd,over_iff.mpr (Eventually.of_forall fun _ _ hi => hi.2.1),
      over_iff.mpr (Eventually.of_forall fun _ _ hi => hi.2.2.2.2)⟩,
    over_iff.mpr (Eventually.of_forall fun _ _ hi => hi.2.2.1)⟩
  filter_upwards [over_iff.mp ((H'.low K).and (H'.simple hb hb' hL k K))]
    with h hi p hp q hq he u w hu hw
  obtain ⟨f,hf,hfu⟩ := representative hu
  obtain ⟨g,hg,hgw⟩ := representative hw
  have h₁ := hi (p,q,f,g) ⟨hp,hq,he,hf,hg⟩
  exact ⟨h₁.1 _ _ hfu hgw,h₁.2 _ _ hfu hgw⟩



theorem locality (J : Collection v d S Λ) (hv : Calibrated v) (hs : Compatible d S) :
    UniformLocalSpectrum (data d S) Λ Λ := by
  let B : Base N := ⟨d,J.base⟩
  let Z := {D : Set (E N) // Label d D}
  let : Finite Z := (Zoom.labels_finite J.base).to_subtype
  choose c hc using fun D : Z => setup (B := B) (D := D.val) ⟨J,D.2⟩ hv hs
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : Z, a < c D :=
    eventually_all.mpr fun D => eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (hc D).pos)
  obtain ⟨a,ha,hp⟩ := (he.and eventually_mem_nhdsWithin).exists
  have hp' : 0 < a := hp
  have H (D : Z) : Setup v B S D.val Λ a := (hc D).lower hp' (ha D).le
  obtain ⟨b,hb,hb'⟩ := exists_between J.base.tube.1
  refine ⟨a/2,half_pos hp',b,hb,?_,?_,?_⟩
  · rintro _ ⟨p,h,rfl⟩
    exact hb'
  · rintro _ ⟨p,h,rfl⟩ _ ⟨q,h',rfl⟩ D _
    rfl
  intro δ hd L hL k K _
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_all.mpr fun D => (H D).comparison hb hb' hd hL k K] with h hi
  rintro _ ⟨p,h₁,rfl⟩ _ ⟨q,h₂,rfl⟩ D hc u w hu hw
  rw [one_mul]
  exact hi ⟨D,hc.2.1⟩ p h₁ q h₂ hc.2.2.2.2 u w hu hw

theorem compact (hv : Calibrated v) (hd : Geometry d) (hb : BoundedDirections d S)
    (hs : Compatible d S) {Y : Directions N} {χ χb : Line}
    (he : ReferenceBounds v (data d S) Y Λ A χ χb b) :
    CompactReferences v (data d S) Y := by
  have J : Collection v d S Λ := ⟨hd,hb,Y,A,χ,χb,b,he⟩
  exact ⟨Λ,A,χ,χb,b,he,J.recovery hv,locality J hv hs⟩


end Corner.MeanSpec
