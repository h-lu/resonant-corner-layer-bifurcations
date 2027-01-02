module
public import Resonant.ModelTail.Forcing

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}
open GraphBounds


lemma jets (hv : Calibrated v) (hm : ModelSmooth M) (he : GraphBounds.Coefficients R S M)
    (hb : 0 ≤ b) (ha : ∀ᶠ i in R.l, |B i| ≤ b)
    (hh : ∀ᶠ i in R.l, RangeAt v M S (R.h i))
    (hy : ∀ᶠ i in R.l, Solves v M (R.h i) (B i) (Y i) (W i))
    (ht : Growth R (fun i => waveNorm (Y i))) (hw : Jets R W) : Jets R Y := by
  have hc : Cost R false B :=
    Cost.of_le (Rate.const R hb) (ha.mono fun i hi => by simpa only [Real.norm_eq_abs] using hi)
  refine Forced.jets ?_ (range_estimate hm hb hh ha) ht (W := W)
  refine ⟨hy.mono (fun i hi => hi.1),hy.mono (fun i hi => hi.2.2),hw,?_⟩
  intro d
  refine (((he.regular hc).step d).add ((wall_regular R S d).mul (Cost.const R (2:ℂ)))).congr ?_
  filter_upwards [hh] with i hi g f hg hf
  simp only [Words.comm,decompose hv hi.valid hi.scale (gen_rapid d hg) hf,
    decompose hv hi.valid hi.scale hg (gen_rapid d hf)]
  ring

structure Local (R : Regime ι) (Y : ι → Wave) : Prop extends Jets R Y where
  decay : ∃ C > 0, ∃ K, Growth R K ∧ ∀ᶠ i in R.l, Moments C (K i) (Y i)

theorem solve (hv : Calibrated v) (hm : ModelSmooth M) (he : GraphBounds.Coefficients R S M)
    (hb : 0 ≤ b) (ha : ∀ᶠ i in R.l, |B i| ≤ b)
    (hh : ∀ᶠ i in R.l, RangeAt v M S (R.h i))
    (hy : ∀ᶠ i in R.l, Solves v M (R.h i) (B i) (Y i) (W i))
    (ht : Growth R (fun i => waveNorm (Y i))) (hw : Local R W) : Local R Y := by
  refine ⟨jets hv hm he hb ha hh hy ht hw.toJets,?_⟩
  obtain ⟨C,hC,K,hk,hd⟩ := hw.decay
  have hr := (show (0:ℝ) < 2 by norm_num).trans_le (radius_ge S hb)
  refine ⟨max (radius S b) C,hr.trans_le (le_max_left ..),_,
    ((Variation.Growth.const hr.le).mul ht R.scale).add hk R.scale,?_⟩
  filter_upwards [ha,hh,hy,hd,nn hk] with i hi hi' hf hj hl
  obtain ⟨δ,hδ⟩ := hi'.arc
  obtain ⟨c,hc,hc'⟩ := hi'.control
  exact moments hv hδ hi'.scale hc hc' hb ((le_abs_self _).trans hi) hf (le_max_left ..)
    (le_add_of_nonneg_right hl) (hj.mono hC.le (le_max_right ..)
      (le_add_of_nonneg_left (mul_nonneg hr.le (Quartic.wave_nonneg _))))

lemma Local.zero (R : Regime ι) : Local R (fun _ => 0) := by
  refine ⟨⟨Eventually.of_forall (fun _ => zero_rapid),fun s => ?_⟩,
    1,one_pos,_,Variation.Growth.const (a := 0) le_rfl,
      Eventually.of_forall fun _ => Moments.zero zero_le_one le_rfl⟩
  have he : run s 0 = 0 := by simpa using run_mul s zero_rapid (0:ℂ)
  rw [he,show waveNorm 0 = 0 by simp [waveNorm,bracket,cylInt]]
  exact Variation.Growth.const le_rfl

end Corner.ModelTail
