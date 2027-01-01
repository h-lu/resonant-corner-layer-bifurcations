module
public import Resonant.SpinSource.Multiplier

@[expose] public noncomputable section
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

lemma frequency (hm : ModelSmooth M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, High h n → h / meridianK M h n ≤ 1 := by
  have ht := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/3:ℝ) < 0)
  filter_upwards [ht.eventually (eventually_ge_atTop (1/M.ρ)),self_mem_nhdsWithin] with h he hh n hn
  have hp : 0 < h := hh
  have hx := (div_le_iff₀' hm.1).mp (he.trans hn)
  have hy : h ≤ meridianK M h n := by
    rw [meridianK,mul_assoc]
    exact le_mul_of_one_le_right hp.le hx
  exact (div_le_one (hp.trans_le hy)).mpr hy

lemma uniform (hx : x ∈ interior G.K) (H : Hit R (G.levels x) N D) :
    ∃ C > 0, ∀ᶠ i in R.l, ∀ h ∈ band (R.h i),
      PairFrame v (G.Y x) (G.levels x) h (N i) (D i) (waves G x h (N i) (D i)) ∧
      ∀ z w, PoleSource.Control (envelope G (N i) (D i) z w) (x,h) C := by
  have hk : {x} ⊆ interior G.K := singleton_subset_iff.mpr hx
  have hm := G.torus (interior_subset hx)
  have hw := ShapeExpansion.waves hx
  obtain ⟨c,hc,_,_,ε,hε,_,hs,_,_,_,hb⟩ := ShapeExpansion.bounds G {x} isCompact_singleton hk
  obtain ⟨A,hA,ha⟩ := hb 0 0 0 0
  obtain ⟨B,hB,hb'⟩ := hb 0 0 0 1
  obtain ⟨C,hC,hd⟩ := hb 0 0 1 0
  refine ⟨A+B+C,by positivity,?_⟩
  filter_upwards [across (R := R) ha,across (R := R) hb',across (R := R) hd,
    SpinCenter.near hm.2.1 hw H hc,SpinCenter.all_high H,across (R := R) (frequency hm.1),
    across (R := R) (Ioo_mem_nhdsGT hε)] with i h₀ h₁ h₂ he hi hv ht h hh
  have hl := he h hh
  have hn := hi h hh
  have hx' := mem_singleton x
  obtain ⟨hf,hg⟩ := (hs x hx' _ (ht _ hh)).2 _ _ hl hn
  exact ⟨hf,controlled (G := G) (n := N i) (m := D i) hg
    (h₀ _ hh _ hx' _ _ hl hn) (h₁ _ hh _ hx' _ _ hl hn) (h₂ _ hh _ hx' _ _ hl hn)
    hA hB hC (hv _ hh _ hn)⟩

lemma waves_pair (hx : x ∈ interior G.K) (H : Hit R (G.levels x) N D)
    (E : Anchor R (G.levels x) N D W) :
    ∃ A > 0, ∀ᶠ i in R.l,
      let u := waves G x (R.h i) (N i) (D i)
      let w := waves G x (W i) (N i) (D i)
      PoleSource.Unit u ∧ PoleSource.Unit w ∧ ∀ z a, Pair (u z a) (w z a) (lag (R.h i) (W i)) A := by
  obtain ⟨C,hC,hc⟩ := uniform hx H
  obtain ⟨B,hB,hb⟩ := fast (axial_rapid G.cal.smooth G.cal.tail) 0
  refine ⟨2*C+B,by positivity,?_⟩
  filter_upwards [hc,E.local_mem,
    R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))] with i hi ht hh
  refine ⟨unit_of_frame (hi _ (inside _)).1,unit_of_frame (hi _ ht).1,fun z a => ?_⟩
  have hv := hb z a
  rw [pow_zero,one_mul] at hv
  exact restore (Orbit.phase_norm (-(N i*a))) (compare (F := envelope G (N i) (D i) z a)
    (x := x) hh ht hC (fun y hy => (hi y hy).2 z a)) hv

end Corner.SpinSource
