module
public import Resonant.PulseEntry.Coeff

@[expose] public noncomputable section
namespace Corner.PulseTrace
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}

abbrev Radius (d : Data N) := ↥(Icc (-d.r₀) d.r₀)

def advect (d : Data N) (f : Batch ι N) : Batch (ι × Radius d) N :=
  fun e t h y => f e.1 t h (d.atR y e.2.val)

def sheet (d : Data N) (p : E N × ℝ → ℝ) : Batch (ι × Radius d) N :=
  fun e _ _ y => p (y,e.2.val)

lemma radius_le (r : Radius d) : |r.val| ≤ d.r₀ := abs_le.mpr r.2

lemma sheet_bound (hd : Geometry d) {p : E N × ℝ → ℝ}
    (hp : ∀ y ∈ d.surface, ∀ r : ℝ, ContDiffAt ℝ ∞ p (y,r)) :
    Uniform d.surface 0 (sheet (ι := ι) d p) := by
  intro n
  induction n generalizing p with
  | zero =>
    have hc : ContinuousOn p (d.surface ×ˢ Icc (-d.r₀) d.r₀) :=
      fun _ hz => (hp _ hz.1 _).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := (hd.surface_compact.prod isCompact_Icc).exists_bound_of_continuousOn hc
    refine ⟨Eventually.of_forall fun h e t x hx =>
      (hp x hx e.2.val).comp (f := fun z : Point N => (z.2,e.2.val)) ((t,h),x)
        (contDiffAt_snd.prodMk contDiffAt_const),fun m => ⟨|C|+1,by positivity,?_⟩⟩
    refine Eventually.of_forall fun h e x hx => ?_
    simp only [sheet,Pi.one_apply,Real.rpow_zero,abs_one,one_pow,mul_one]
    exact (hC (x,e.2.val) ⟨hx,e.2.2⟩).trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))
  | succ n ih =>
    refine ⟨ih hp,fun α => ?_⟩
    rcases α with _|(_|i)
    · rw [show act none (sheet (ι := ι) d p) = 0 by ext; simp [act,sheet]]
      exact zero_fast _ _ _ _
    · rw [show act (some none) (sheet (ι := ι) d p) = 0 by ext; simp [act,actD,sheet]]
      exact zero_fast _ _ _ _
    exact ih (p := fun z => fderiv ℝ (fun x => p (x,z.2)) z.1 (RefBuild.axis i))
      fun y hy r => (NormalODE.left_reg (hp y hy r) (by simp)).clm_apply contDiffAt_const

def jac (d : Data N) (i j : Fin N) (z : E N × ℝ) :=
  fderiv ℝ (fun y => d.atR y z.2) z.1 (RefBuild.axis i) j

lemma jac_bound (hd : Geometry d) (i j : Fin N) :
    Uniform d.surface 0 (sheet (ι := ι) d (jac d i j)) := by
  apply sheet_bound hd
  intro y hy r
  have hh : ContDiffAt ℝ ∞
      (Function.uncurry (fun z : E N × ℝ => fun x => d.atR x z.2)) ((y,r),y) :=
    (atR_smooth hd hy r).comp (f := fun z : (E N × ℝ) × E N => (z.2,z.1.2)) ((y,r),y)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (y,r)
    ((hh.fderiv (g := Prod.fst) (m := ∞) contDiffAt_fst (by simp)).clm_apply
      (contDiffAt_const (c := RefBuild.axis i)))


end Corner.PulseTrace
