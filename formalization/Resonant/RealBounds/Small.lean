module
public import Resonant.RealBounds.JointBounds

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


variable {i : ι} {h t a : ℝ} {j : ℕ} {V : Family N} {P : FieldsW N}

lemma correction_deriv (hg : ∀ᶠ x in 𝓝 (0:ℝ), GraphPoint B U j h a V P t x)
    {y : E N} (hy : y ∈ B.d.closed) :
    let w := profile B U j (timeH h t) a
    let A := RankOne.op B U j (timeH h t)
    deriv (fun x => (field P h t x - x • V t) y) 0 =
      A (-((2:ℝ) • (w 0 * deriv w 0))) ⟨y,hy⟩ := by
  let w := profile B U j (timeH h t) a
  let A := RankOne.op B U j (timeH h t)
  let e := err B U (timeH h t)
  let z : B.d.closed := ⟨y,hy⟩
  have he : (fun x => (field P h t x - x • V t) y) =ᶠ[𝓝 (0:ℝ)]
      fun x => A (-(e + w x ^ 2)) z := by
    filter_upwards [hg] with x hx
    have hr := hx.rep.sub (hx.vec.smul x)
    exact (hr z).trans (congrArg (fun u : X B => u z) (fixed_iff.mp (solves_graph hx.good)))
  have hw : HasDerivAt w (deriv w 0) 0 :=
    ((analytic hg.self_of_nhds.good).1.differentiableAt (by simp)).hasDerivAt
  have hh := A.hasFDerivAt.comp_hasDerivAt 0 (((deriv_sq hw).const_add e).neg)
  have hd := (ContinuousMap.evalCLM ℝ z : X B →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
  exact he.deriv_eq.trans hd.deriv

def waveAt (B : Base N) (U : Family N) (R : Regime ι) (σ : ι → ℝ)
    (I : ι → ℕ) (K : ℝ) (i : ι) :=
  profile B U (I i) (point R σ i) ((R.h i^K)^4)

def tailAt (B : Base N) (U : Family N) (R : Regime ι) (σ : ι → ℝ)
    (I : ι → ℕ) (K : ℝ) (i : ι) :=
  let w := waveAt B U R σ I K i
  rightOp B U R I i (σ i) (-((2:ℝ) • (w 0 * deriv w 0)))

namespace Sample
variable (s : Sample B U R σ 0 I L A₀ K T p)
include s

lemma sensitivity : Cost R false (fun i => deriv (waveAt B U R σ I K i) 0) := by
  have hw := s.wave 1
  apply (hw.next (Cost.const R ((0:ℝ),(1:ℝ)))).val.congr
  filter_upwards [hw.reg] with i hi
  have ht := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) (σ i)).prodMk (hasDerivAt_id' (0:ℝ)))
  exact ht.deriv

lemma tiny (hp : panels B U R I K T p F W) :
    Cost R true (fun i => waveAt B U R σ I K i 0) ∧ Cost R true (tailAt B U R σ I K) := by
  have ha := (s.frame.right 0).val
  have he := (flat_error s.frame.reg s.frame.flat s.frame.time 0 0).base.val
  have hx := apply_right ha he
  have hw : Cost R true (fun i => waveAt B U R σ I K i 0) := by
    apply Cost.of_le (Rate.prod (Rate.const R (show 0 ≤ (2:ℝ) by norm_num)) hx
      (Eventually.of_forall fun _ => norm_nonneg _))
    filter_upwards [hp,s.center] with i hi hc
    have h := (hi.graph (σ i,0) hc).good.small
    rw [drive,zero_smul,zero_sub,norm_neg] at h
    rw [waveAt,profile,RankOne.wave,drive,zero_smul,zero_sub]
    exact h
  refine ⟨hw,?_⟩
  exact apply_right ha ((Cost.zero R true).sub ((hw.mul s.sensitivity).smul
    (Cost.const R (2:ℝ))) |>.congr (g := fun i => -((2:ℝ) • (waveAt B U R σ I K i 0 *
      deriv (waveAt B U R σ I K i) 0))) (Eventually.of_forall fun _ => (zero_sub _).symm))

end Sample

end Corner.RealBounds
