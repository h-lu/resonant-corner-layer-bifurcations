module
public import Resonant.Mixed.Moving
public import Resonant.RankOne.Tracks

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}
variable {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T : ℝ}

def freq (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) :=
  fun i t => Crossing.reduced B U (I i) (timeH (R.h i) t)
def mode (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) :=
  fun i t => vector B U (I i) (timeH (R.h i) t)
def eig (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) :=
  fun i => value B U (R.h i) (I i)
def rightOp (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) :=
  fun i t => op B U (I i) (timeH (R.h i) t)
def adjusted (B : Base N) (U : Family N) (i : ℕ) (h : ℝ) :=
  centerOp (potential B U h) (Crossing.reduced B U i h) (vector B U i h)

structure FrameBounds (B : Base N) (U : Family N) (R : Regime ι) (σ : ι → ℝ)
    (I : ι → ℕ) (L A₀ : ℝ) : Prop extends Scope B U R σ I L A₀ where
  near : ∀ᶠ i in R.l, ∀ᶠ h in 𝓝 (point R σ i), Frame B U h (I i) (R.h i ^ L) (R.h i ^ A₀)
  stable : ∀ᶠ i in R.l, Stable (adjusted B U (I i) (point R σ i))
  pot : ∀ n k, Fields R σ false n k (timePot B U R)

namespace FrameBounds
variable (h : FrameBounds B U R σ I L A₀)
include h

lemma moving : Moving R σ (timePot B U R) (freq B U R I) (mode B U R I)
    (fun i => radius (point R σ i) (R.h i ^ L)) := by
  obtain ⟨ε,he,hg⟩ := interval B h.reg
  have hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (freq B U R I i) (σ i) ∧
      ContDiffAt ℝ ∞ (mode B U R I i) (σ i) := by
    filter_upwards [h.near,(time_down h.time).eventually (Ioo_mem_nhdsGT he)] with i hi ht
    have hv := vector_smooth hg ht (hi.mono fun _ h' => h'.margin) hi.self_of_nhds.oriented
    have hx := (time_smooth (R.h i)).contDiffAt (x := σ i)
    exact ⟨(hv.1.div (contDiffAt_id.pow 2)
      (pow_ne_zero _ hi.self_of_nhds.margin.reg.pos.ne')).comp _ hx,hv.2.comp _ hx⟩
  refine ⟨h.toScope.line,?_,hs.mono fun _ hi => hi.1,hs.mono fun _ hi => hi.2,h.stable⟩
  filter_upwards [h.near] with i hi
  filter_upwards [(time_smooth (R.h i)).continuous.continuousAt.eventually hi] with t ht
  exact ⟨_,at_margin ht.margin ht.unit.fixed ht.unit.norm⟩

lemma vec (n k : ℕ) : Fields R σ false n k (mode B U R I) :=
  h.moving.spatial (h.pot n) k

lemma reduced (n : ℕ) : Path R σ false n (freq B U R I) :=
  (h.moving.jets (h.pot n 0).base).1

lemma eigen (n : ℕ) : Path R σ false n (eig B U R I) := by
  apply (((Run.clock h.time n).pow 2).mul (h.reduced n)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun t => level_eq B U (I i) _

lemma right (n : ℕ) : Path R σ false n (rightOp B U R I) := by
  have hg := (h.pot n 0).base.green (h.reduced n) (h.vec n 0).base h.toScope.line
  apply (hg.smul ((Run.inv_clock h.time n).pow 2)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun t => by
    dsimp only
    rw [inv_pow]
    rfl

lemma mass_path (n : ℕ) :
    Path R σ false n (fun i => mass B U (I i) (R.h i)) :=
  let hv := (h.vec n 0).base
  hv.pairing (hv.mul hv)

lemma inverse_mass :
    Cost R false (fun i => (mass B U (I i) (R.h i) (σ i))⁻¹) := by
  apply Cost.of_le ((inv_power R A₀).mul_left (Cost.const _ (2:ℝ)))
  filter_upwards [h.frames] with i hi
  have he : 0 < R.h i ^ A₀ := hi.pos
  have hh : R.h i ^ A₀ / 2 < mass B U (I i) (R.h i) (σ i) := hi.lower
  have hpos : 0 < mass B U (I i) (R.h i) (σ i) := hi.oriented.2
  rw [Real.norm_of_nonneg (inv_pos.mpr hpos).le]
  refine (one_div _).symm.le.trans ((one_div_le_one_div_of_le (half_pos he) hh.le).trans ?_)
  exact (show 1 / (R.h i ^ A₀ / 2) = 2 * (R.h i ^ A₀)⁻¹ by field_simp).le.trans
    (le_abs_self _)

end FrameBounds
end Corner.Mixed
