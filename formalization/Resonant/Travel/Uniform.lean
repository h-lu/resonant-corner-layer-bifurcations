module
public import Resonant.Travel.Compare

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

structure Sample (N : ℕ) where
  first : Base N
  second : Base N
  label : Set (E N)
  u : Field N
  w : Field N

def eventSet (S : Set (Data N)) (U V : Refs N) (δ : Line) (r : ℝ) (f : Field N)
    (h : ℝ) : Set (Sample N) :=
  {p | p.first.d ∈ S ∧ p.second.d ∈ S ∧ CommonLowerJets p.first.d p.second.d p.label ∧
    SliceCut p.first.d p.label r (2*r) f ∧
    Chosen p.first.d (U p.first.d p.label) h δ p.u ∧
    Chosen p.second.d (V p.second.d p.label) h δ p.w}

def small : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩

lemma for_cut (h₁ : Setup v S U a) (h₂ : Setup v S V a) (hδ : Flat δ)
    (hr : 0 < r) (ht : ∀ d ∈ S, 4*r < d.r₀) (hf : ContDiff ℝ ∞ f)
    (hL : 0 < L) (hc : Controls v S U V k) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ eventSet S U V δ r f h,
      CheckAt p.first.d p.second.d p.label U V p.u p.w h a r L k K := by
  let A := eventSet S U V δ r f
  let R := across small A
  let X := ℝ × Sample N
  let B : X → Base N := fun p => p.2.first
  let B' : X → Base N := fun p => p.2.second
  let D : X → Set (E N) := fun p => p.2.label
  let F : X → Family N := fun p _ => p.2.u
  let G : X → Family N := fun p _ => p.2.w
  have hh : ∀ᶠ p in R.l, p.2 ∈ A p.1 := over_iff.mpr (Eventually.of_forall fun _ _ h => h)
  have H : Link R v S U V a δ B B' D F G r f := by
    refine ⟨⟨h₁,hδ,?_,?_,?_⟩,⟨h₂,hδ,?_,?_,?_⟩,?_,hr,ht,hf,?_⟩
    · exact hh.mono fun _ h => h.1
    · exact hh.mono fun _ h => h.2.2.1.2.1
    · exact hh.mono fun _ h => h.2.2.2.2.1
    · exact hh.mono fun _ h => h.2.1
    · exact hh.mono fun _ h => h.2.2.1.2.2.1
    · exact hh.mono fun _ h => h.2.2.2.2.2
    · exact hh.mono fun _ h => h.2.2.1
    exact hh.mono fun _ h => h.2.2.2.1
  filter_upwards [over_iff.mp ((H.low K).and (H.simple hL hc K))] with h hi p hp
  obtain ⟨hl,hg⟩ := hi p hp
  refine ⟨?_,hg⟩
  intro j hj
  obtain ⟨b,c,hb,hc,he⟩ := hl j hj
  exact ⟨b,c,hb,hc,fun hs => he (hs.trans (half_le_self h₁.pos.le))⟩

lemma all_pairs (h₁ : Setup v S U a) (h₂ : Setup v S V a) (hδ : Flat δ)
    (hr : 0 < r) (ht : ∀ d ∈ S, 4*r < d.r₀) (hL : 0 < L) (hc : Controls v S U V k) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets d e D →
      ∀ u w, ComparisonField d D (U d D) h (δ h) u →
        ComparisonField e D (V e D) h (δ h) w → CheckAt d e D U V u w h a r L k K := by
  obtain ⟨F,hF,hf,he⟩ := finite_cuts h₁.data hr (by linarith : r < 2*r)
  filter_upwards [(eventually_all_finite hF).mpr
    (fun f ht' => for_cut h₁ h₂ hδ hr ht (hf f ht') hL hc K)]
    with h hi d hd e he' D hD u w hu hw
  obtain ⟨f,hf,hc⟩ := he d hd (by linarith [ht d hd]) D hD.2.1
  obtain ⟨u',hu',hu''⟩ := representative hu
  obtain ⟨w',hw',hw''⟩ := representative hw
  let p : Sample N := ⟨⟨d,h₁.data.1 d hd⟩,⟨e,h₂.data.1 e he'⟩,D,u',w'⟩
  exact (hi f hf p ⟨hd,he',hD,hc,hu',hw'⟩).replace hu'' hw''

lemma uniform (H : Sheet v S U) (H' : Sheet v S V) (h : ∀ k, Controls v S U V k) :
    UniformLocalSpectrum S U V := by
  obtain ⟨a,ha⟩ := setup H
  obtain ⟨b,hb⟩ := setup H'
  obtain ⟨r,hr,ht,he⟩ := common_radius H.smooth
  have hp := lt_min ha.pos hb.pos
  refine ⟨min a b / 2,half_pos hp,r,hr,fun _ hd => by linarith [ht _ hd],he,?_⟩
  intro δ hδ L hL k K _
  refine ⟨1,one_pos,?_⟩
  filter_upwards [all_pairs (ha.le hp (min_le_left ..)) (hb.le hp (min_le_right ..))
    hδ hr ht hL (h k) K] with h hi
  rw [one_mul]
  exact hi

end Corner.Travel
