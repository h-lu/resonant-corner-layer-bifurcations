module
public import Resonant.Locality.Uniqueness
public import Resonant.Virial.Drift

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Virial
def tracked (s : ℝ) (G : ℝ → Line) := fun t => G t (s*Real.exp (-t))

lemma track {G : ℝ → Line}
    (h : DifferentiableAt ℝ (Function.uncurry G) (0,s)) :
    HasDerivAt (tracked s G) (deriv (fun t => G t s) 0 - s * deriv (G 0) s) 0 := by
  let L := fderiv ℝ (Function.uncurry G) (0,s)
  have he : HasFDerivAt (Function.uncurry G) L (0,s) := h.hasFDerivAt
  have hea : HasFDerivAt (Function.uncurry G) L ((fun t : ℝ => (t,s)) 0) := he
  have ha : deriv (fun t => G t s) 0 = L (1,0) :=
    by
      have h₁ := hea.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) s))
      exact h₁.deriv
  have hb : deriv (G 0) s = L (0,1) :=
    (he.comp_hasDerivAt s ((hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id' s))).deriv
  have hs : HasDerivAt (fun t => s*Real.exp (-t)) (-s) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).neg.exp.const_mul s
  have he' : HasFDerivAt (Function.uncurry G) L (0,s*Real.exp (-(0:ℝ))) := by simpa using he
  rw [ha,hb,← smul_eq_mul,← map_smul,← map_sub,
    show (1,0) - s • ((0,1):ℝ × ℝ) = (1,-s) by ext <;> simp]
  exact he'.comp_hasDerivAt 0 ((hasDerivAt_id' 0).prodMk hs)

def jet (d : Data N) (U : Family N) (A : Coeff N) (k : ℕ) (h : ℝ) (y : E N)
    (t s : ℝ) := jetError d U A k (h*Real.exp t) y s

def adjusted (d : Data N) (U : Family N) (A : Coeff N) (k : ℕ) (h : ℝ) (y : E N)
    (s : ℝ) := logD 1 (fun t => jetError d U A k t y s) h -
      s * deriv (jetError d U A k h y) s

lemma jet_track (hA : Expansion v d D U A) (hu : Virial.Regular d U h)
    (hy : y ∈ d.surface) (hx : d.atR y (h*s) ∈ d.closed) (k : ℕ) :
    HasDerivAt (tracked s (jet d U A k h y)) (adjusted d U A k h y s) 0 := by
  have ht : DifferentiableAt ℝ (Function.uncurry (jet d U A k h y)) (0,s) := by
    let H := fun z : ℝ × ℝ => h * Real.exp z.1
    have hH : Differentiable ℝ H := by unfold H; fun_prop
    have hp : DifferentiableAt ℝ (fun z : ℝ × ℝ => (H z,d.atR y (H z*z.2))) (0,s) := by
      unfold H Data.atR
      fun_prop
    have h₀ : DifferentiableAt ℝ (Function.uncurry (Z d U))
        (H (0,s),d.atR y (H (0,s)*s)) := by
      simpa [H] using (hu _ hx).differentiableAt one_ne_zero
    change DifferentiableAt ℝ (fun z => Z d U (H z) (d.atR y (H z*z.2)) -
      2 * ∑ i ∈ Finset.range (k+1), H z ^ i * A i y z.2) (0,s)
    refine DifferentiableAt.fun_sub (h₀.comp (f := fun z => (H z,d.atR y (H z*z.2))) (0,s) hp)
      (DifferentiableAt.fun_mul (differentiableAt_const _) ?_)
    apply DifferentiableAt.fun_sum
    intro i _
    have H' : DifferentiableAt ℝ (Function.uncurry (A i)) ((fun z : ℝ × ℝ => (y,z.2)) (0,s)) :=
      (hA.2.1 i y hy s).differentiableAt (by simp)
    exact ((hH _).pow _).mul (H'.comp (f := fun z : ℝ × ℝ => (y,z.2)) (0,s)
      ((differentiableAt_const _).prodMk differentiableAt_snd))
  have he : jet d U A k h y 0 = jetError d U A k h y := by ext; simp [jet]
  simpa only [he,jet,adjusted,logD,iteratedDeriv_one,Real.exp_zero,mul_one] using
    (track (G := jet d U A k h y) ht)
end Corner.Locality
