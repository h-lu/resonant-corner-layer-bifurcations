module
public import Resonant.RealBounds.Sample

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}

namespace Sample
variable (s : Sample B U R σ x I L A₀ K T p)
include s

lemma wave (n : ℕ) : Path R (amps σ x) false n (alongW B U R I K) := by
  have hd := Run.fixed (R := R) (τ := amps σ x) (n := n) (Cost.power R K)
  have hi := Run.fixed (R := R) (τ := amps σ x) (n := n) (inv_power R K)
  have ha := (s.amplitude n).mul (hi.pow 5)
  have hq : Path R (amps σ x) false n (fun i z => z.2 / (R.h i ^ K)^5) := by
    simpa only [div_eq_mul_inv,inv_pow] using ha
  have hp := (s.frame.param n K).fst (x := x)
  have h := (hp.prod hq).map ScalarModel.W_reg (s.small.prodMk_nhds s.normed)
  apply (h.smul (hd.pow 4)).congr
  filter_upwards [R.pos] with i hh
  refine Eventually.of_forall fun z => ?_
  let t := timeH (R.h i) z.1
  exact (ScalarModel.answer_args (T := RankOne.op B U (I i) t)
    (v := vector B U (I i) t) (e := err B U t) (x := z.2)
    (l := pair B (vector B U (I i) t)) (b := level B U (I i) t)
    (M := mass B U (I i) (R.h i) z.1) (Real.rpow_pos_of_pos hh K).ne').symm

lemma response (n : ℕ) : Path R (amps σ x) false n (alongG B U R I K) := by
  have hv := (s.frame.vec n 0).base.fst (x := x)
  have he := (flat_error s.frame.reg s.frame.flat s.frame.time n 0).base.bounded.fst (x := x)
  exact ((s.frame.eigen n).fst.mul (s.amplitude n)).add
    (hv.pairing (he.add ((s.wave n).pow 2)))

lemma spatial (hg : ∀ᶠ i in R.l, ∀ z ∈ rect (R.h i) p T,
    GraphPoint B U (I i) (R.h i) ((R.h i^K)^4) (F i) (W i) z.1 z.2)
    (n k : ℕ) : Fields R (amps σ x) false n k (alongW B U R I K) := by
  induction k with
  | zero => exact (s.wave n).spatial
  | succ k ih =>
    have hp := (s.frame.pot n k).fst (x := x)
    have he := (flat_error s.frame.reg s.frame.flat s.frame.time n k).lower.fst (x := x)
    have hx := ((s.frame.vec n k).fst.smul (s.response n)).sub (he.add ih.sqField)
    have hi := ((Run.inv_clock s.frame.time n).pow 2).fst (x := x)
    have hv := (((field_one B R (amps σ x) n k).sub hp).timesField ih).add (hx.smul hi)
    apply hv.gain.congrOn s.on_box (s.wave n).reg
    filter_upwards [hg] with i hh
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    have hf := (hh z hz).sec.force (hh z hz).good
    rw [Forced,← inv_pow] at hf
    exact hf.symm

lemma correction (hg : ∀ᶠ i in R.l, ∀ z ∈ rect (R.h i) p T,
    GraphPoint B U (I i) (R.h i) ((R.h i^K)^4) (F i) (W i) z.1 z.2)
    (n k : ℕ) : Fields R (amps σ x) false n k (alongZ B U R I K) :=
  (s.spatial hg n k).sub ((s.frame.vec n k).fst.smul (s.amplitude n))

end Sample

end Corner.RealBounds
