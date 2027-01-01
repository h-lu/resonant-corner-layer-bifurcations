module
public import Resonant.Away.Branch
public import Corner.Control

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Nonlinear Folds Reduce Away
variable {N : ℕ} {B : Base N} {D : Set (E N)} {U : Family N} {v : Normal}
  {ι : Type} {R : Regime ι} {g : ι → Field N} {h : ℝ} {f : Field N} {u q y : X B}

lemma diff_acts (hf : Solves B.d h f) (hr : ClassicalField B.d (U h))
    (hu : Realizes B (U h) u) (hq : Realizes B (residual B.d U h) q)
    (hy : Realizes B (diff U h f) y) :
    Acts h u y (-(q+y^2)) := by
  have hs := diff_classical (B := B) hf hr
  apply Acts.of_classical hf.1 hs hu hy
  intro x hx
  have he := (diff_solves (B := B) (U := U) hf).2.2 x hx
  rw [lift_identity (B := B) hf.1 hr hs x.2] at he
  rw [ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,← hy x,← hq x]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hf.1.ne'))

/-- No invertibility hypothesis. Spatial differentiation uses the fixed
Neumann resolvent on the already small correction. -/
theorem spatial_jets (B : Base N) (hU : Reference v B.d D U)
    (hs : ∀ᶠ i in R.l, Solves B.d (R.h i) (g i))
    (he : ∀ P : ℝ, ∀ᶠ i in R.l, SupLE B.d (g i - U (R.h i)) (R.h i ^ P))
    (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, JetBound B.d (g i) (U (R.h i)) k (R.h i ^ K) := by
  let z := fun i => trace B (U (R.h i))
  let p := fun i => trace B (residual B.d U (R.h i))
  have hreg := R.down.eventually (Zoom.smoothN hU.1)
  have hz : ∀ᶠ i in R.l, Realizes B (U (R.h i)) (z i) :=
    hreg.mono fun _ hi => trace_eq B hi.2
  have hp : ∀ᶠ i in R.l, Realizes B (residual B.d U (R.h i)) (p i) :=
    (R.down.eventually (Zoom.residual_flat hU.2.1).1).mono fun _ hi => trace_eq B (hi trivial).1
  obtain ⟨G,hG⟩ := select_eventually (hs.mono fun _ hi => Zoom.smooth_solution B.ok hi)
  let w := fun i => (R.h i)⁻¹ • (trace B (G i) - z i)
  have hw : ∀ᶠ i in R.l, Realizes B (diff U (R.h i) (g i)) (w i) := by
    filter_upwards [hz,hG] with i hi hg
    have hr : Realizes B (g i) (trace B (G i)) := fun x =>
      (hg.2 x.2).trans (trace_eq B hg.1 x)
    exact (hr.sub hi).smul _
  have hc : Cost R true w := by
    intro P
    filter_upwards [hw,he (P+1),R.pos] with i hi he' hh
    rw [ContinuousMap.norm_le _ (Real.rpow_nonneg hh.le _)]
    intro x
    rw [← hi x,diff,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,
      inv_mul_le_iff₀ hh,mul_comm,← Real.rpow_add_one hh.ne',Real.norm_eq_abs]
    exact he' _ x.2
  have hj := correction_jets (reference_jets hU.1 hU.2.2.1 hU.2.1 hz)
    (residual_jets R hU.2.1 hp) hc (by
      filter_upwards [hs,hreg,hz,hp,hw] with i hi hr hu hv hy
      exact Acts.iff_eq.mp (diff_acts hi hr.1 hu hv hy)) k
  have hsp : Spatial R true B.d k (fun i => G i - U (R.h i)) := by
    refine (hj.smul (Cost.h R)).spatial ?_ ?_
    · filter_upwards [hreg,hG] with i hi hg x hx
      exact (hg.1 _ hx).sub (hi.2 _ hx)
    filter_upwards [hz,hG,R.pos] with i hi hg hh
    dsimp only [w]
    rw [smul_inv_smul₀ hh.ne']
    exact (trace_eq B hg.1).sub hi
  filter_upwards [hsp.flat K,hG] with i hi hg x hx
  have h₁ : g i - U (R.h i) =ᶠ[𝓝 x] G i - U (R.h i) :=
    ((hg.2.mono subset_closure).eventuallyEq_of_mem (B.ok.isOpen.mem_nhds hx)).sub
      EventuallyEq.rfl
  rw [(h₁.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hi x (subset_closure hx)

end Corner.Inner
