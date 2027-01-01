module
public import Resonant.ParamTrace.Limit
public import Resonant.Mixed.ProductDomain

@[expose] public noncomputable section
namespace Corner.ParamTrace
open Mixed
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


variable {σ : ι → W} {F : ι → Y × W → Z} [Law R P]
lemma product (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (F i) (τ i,σ i))
    (hw : Run R σ P n (onRight F τ))
    (hv : ∀ k, k+1 = n → ∀ v, Cost R false v →
      Run R (fun i => (τ i,σ i)) P k (fstStep F v)) :
    Run R (fun i => (τ i,σ i)) P n F := by
  induction n generalizing F with
  | zero => exact ⟨hs,hw.val⟩
  | succ n ih =>
    have hL := hv n rfl
    have hR (v : ι → W) (hc : Cost R false v) :
        Run R (fun i => (τ i,σ i)) P n (sndStep F v) := by
      apply ih (hs.mono fun _ hi =>
        (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
        ((hw.next hc).congr (right_step hs v))
      rintro k rfl u hu
      exact ((hL u hu).next ((Cost.zero (Y := Y) R false).prod hc)).congr
        (commute hs (fun i => (0,v i)) (fun i => (u i,0)))
    refine ⟨hs,hw.val,fun v hc => ?_⟩
    have hl := hL (Prod.fst ∘ v) (hc.clm (ContinuousLinearMap.fst ℝ Y W))
    have hr := hR (Prod.snd ∘ v) (hc.clm (ContinuousLinearMap.snd ℝ Y W))
    apply Run.test (Run.congr (hl.add hr) _)
    refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
    simp only [fstStep,sndStep,step,Function.comp_apply,← map_add,Prod.mk_add_mk,
      add_zero,zero_add]




variable {U : ι → ℝ × ℝ → Z} {r s : ι → ℝ}
def time (U : ℝ × ℝ → Z) (j : ℕ) (z : ℝ × ℝ) :=
  iteratedDeriv j (fun t => U (t,z.2)) z.1

lemma next_time {u : ℝ × ℝ → Z} (k : ℕ) {z : ℝ × ℝ}
    (h : DifferentiableAt ℝ (time u k) z) (v : ℝ) :
    fderiv ℝ (time u k) z (v,0) = v • time u (k+1) z := by
  have ht := h.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have he : time u (k+1) z = fderiv ℝ (time u k) z (1,0) := by
    rw [time,iteratedDeriv_succ]
    exact ht.deriv
  rw [he,← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]

lemma smooth_time {u : ℝ × ℝ → Z} (k : ℕ) {z : ℝ × ℝ}
    (h : ContDiffAt ℝ ∞ u z) : ContDiffAt ℝ ∞ (time u k) z := by
  induction k with
  | zero => simpa only [time,iteratedDeriv_zero,Prod.mk.eta] using! h
  | succ k ih =>
    apply ((ih.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))).congr_of_eventuallyEq
    filter_upwards [nearby ih] with w hw
    exact ((next_time k hw 1).trans (one_smul ..)).symm

lemma two (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (U i) (r i,s i))
    (hb : ∀ k m, P (fun i => iteratedDeriv m (fun a => time (U i) k (r i,a)) (s i)))
    (n : ℕ) :
    Run R (fun i => (r i,s i)) P n U := by
  suffices hg : ∀ j, Run R (fun i => (r i,s i)) P n (fun i => time (U i) j) by
    simpa only [time,iteratedDeriv_zero,Prod.mk.eta] using! hg 0
  induction n with
  | zero => exact fun j => ⟨hs.mono fun _ hi => smooth_time _ hi,
      by simpa only [Test,iteratedDeriv_zero] using hb j 0⟩
  | succ n ih =>
    intro j
    have hr := hs.mono fun _ hi => smooth_time j hi
    apply product hr
    · apply Run.via_levels _ (fun k _ => hb j k)
      filter_upwards [hr] with i hi
      exact hi.comp (f := fun a => (r i,a)) (s i) (contDiffAt_const.prodMk contDiffAt_id)
    · intro k he v hv
      obtain rfl := Nat.succ.inj he
      apply ((ih (j+1)).smul (Run.fixed hv)).congr
      filter_upwards [hr] with i hi
      exact (nearby hi).mono fun _ hh => next_time j hh (v i)


end Corner.ParamTrace
