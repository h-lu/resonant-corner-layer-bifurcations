module
public import Resonant.Separation.Restriction

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

lemma inner (s : Paths B R L A₀ T P f) (hW : T ≤ W) (h : Recognized B R f K W L P) :
    Paths B R L A₀ W P f := by
  apply reduced s le_rfl hW
  filter_upwards [s.slices,R.scale,(graph_one s).tends,h] with i hi hs ht hr
  have hw := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hW
  have he := persists (G := fun a => ((f i).graph a).G) (S := times R P i) isCompact_Icc
    (Real.rpow_pos_of_pos hs.1 W) hw ht
    (fun t hx => edges (G := ((f i).graph 0).G t) (hr t hx).2
      (hi.self_of_nhds t hx).frame.2.2.2.2)
  filter_upwards [hi,he] with a ha hb t h
  exact restrict_minimum (ha _ h).minimum hw (ha _ h).frame.2.2.2.2 (hb _ h)

lemma enclose (s : Paths B R L A₀ T P f) (hW : T ≤ W) (hk : 5*K < W)
    (hb : A₀ + 5*K < β) (h : Recognized B R f K W L P)
    (h₁ : Tendsto (start (pars B R f K)) (during R P).l (𝓝 0))
    (h₂ : Background B R f K W L β P) :
    Room B R L A₀ K W P β f := by
  refine ⟨inner s hW h,hk,hb,h₁,h₂.mono fun _ hi _ ht => (hi _ ht).1,
    h₂.mono fun _ hi _ ht => (hi _ ht).2,?_⟩
  exact h.mono fun _ hi z hz => (hi _ hz.1).1 _ (abs_le.mpr hz.2)

lemma Source.choose (s : Source B R L A₀ T p f) :
    ∃ β > (0:ℝ), ∀ᶠ P : ℝ in atTop, p < P ∧ ∃ K W, T < W ∧ Room B R L A₀ K W P β f := by
  obtain ⟨K,hc,hk⟩ := (s.controls_at.and s.decays).exists
  obtain ⟨W,hr,hW,hw⟩ := ((s.recognized hc).and
    ((eventually_gt_atTop T).and (eventually_gt_atTop (5*K)))).exists
  obtain ⟨β,hd,hβ,hb⟩ := ((hc.disks W L).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop (A₀+5*K)))).exists
  refine ⟨β,hβ,?_⟩
  filter_upwards [eventually_gt_atTop p,hr,hk,hd] with P hp h₁ h₂ h₃
  exact ⟨hp,K,W,hW,enclose (shorten s.toPaths hp.le) hW.le hw hb h₁ h₂ h₃⟩
end Corner.Separation
