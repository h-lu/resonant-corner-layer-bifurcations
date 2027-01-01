module
public import Resonant.Smooth.Resolver

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


/-- Local regularity up to the closure. The coordinate derivatives are
taken on the actual open domain. Their continuous traces are supplied
by local Hölder extensions of those derivatives. -/
def AtB (Ω : Set (E N)) (x : E N) : ℕ → Field N → Prop
  | 0, f => ∃ g, Half x g ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → g y = f y
  | k+1, f => AtB Ω x k f ∧ (∀ᶠ y in 𝓝 x, y ∈ Ω → DifferentiableAt ℝ f y) ∧
      ∀ i : Fin N, AtB Ω x k (D f (standard i))

def Bar (d : Data N) (n : ℕ) (f : Field N) := ∀ x ∈ d.closed, AtB d.Ω x n f

namespace AtB
variable {k : ℕ}

lemma down (h : AtB Ω x (k+1) f) : AtB Ω x k f := by rw [AtB] at h; exact h.1

lemma mono (h : AtB Ω x n f) (hle : k ≤ n) : AtB Ω x k f := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.down

lemma diff (h : AtB Ω x (k+1) f) : ∀ᶠ y in 𝓝 x, y ∈ Ω → DifferentiableAt ℝ f y := by
  rw [AtB] at h; exact h.2.1

lemma coord (h : AtB Ω x (k+1) f) (i) : AtB Ω x k (D f (standard i)) := by
  rw [AtB] at h; exact h.2.2 i

lemma of_half (h : Half x f) : AtB Ω x 0 f := ⟨f,h,Eventually.of_forall fun _ _ => rfl⟩

lemma congr (h : AtB Ω x n f) (ho : IsOpen Ω)
    (he : ∀ᶠ y in 𝓝 x, y ∈ Ω → g y = f y) : AtB Ω x n g := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨w,hw,hw'⟩ := h
    exact ⟨_,hw,(hw'.and he).mono fun _ ha hy => (ha.1 hy).trans (ha.2 hy).symm⟩
  | succ k ih =>
    have hj : ∀ᶠ y in 𝓝 x, y ∈ Ω → g =ᶠ[𝓝 y] f := by
      filter_upwards [he.eventually_nhds] with y hy hy'
      filter_upwards [hy,ho.mem_nhds hy'] with z hz hz'
      exact hz hz'
    rw [AtB]
    exact ⟨ih h.down he,(h.diff.and hj).mono fun _ hh hy =>
      (hh.1 hy).congr_of_eventuallyEq (hh.2 hy),
      fun i => ih (h.coord i) (hj.mono fun _ hh hy => by rw [D,D,(hh hy).fderiv_eq])⟩

lemma from_c (hf : ContDiffAt ℝ (n+1 : ℕ) f x) : AtB Ω x n f := by
  induction n generalizing f with
  | zero => exact of_half (Half.of_c1 (by simpa using hf))
  | succ k ih =>
    have h₁ : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) f x :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k+1))
    rw [AtB]
    refine ⟨ih h₁,(h₁.eventually (by simp)).mono fun _ h _ => h.differentiableAt (by simp),?_⟩
    exact fun i => ih ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma smooth (hf : ContDiffAt ℝ ∞ f x) : AtB Ω x n f := from_c (hf.of_le (by simp))

lemma const (a : ℝ) : AtB Ω x n (fun _ => a) := smooth contDiffAt_const

lemma neg (h : AtB Ω x n f) (ho : IsOpen Ω) : AtB Ω x n (fun y => -f y) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,hg,he⟩ := h
    exact ⟨_,hg.neg,he.mono fun _ ha hy => congrArg Neg.neg (ha hy)⟩
  | succ n ih =>
    rw [AtB]
    refine ⟨ih h.down,h.diff.mono fun _ hh hy => (hh hy).neg,fun i =>
      (ih (h.coord i)).congr ho ?_⟩
    filter_upwards [h.diff] with y hy hy'
    simp [D]

lemma plus (h : AtB Ω x n f) (hg : AtB Ω x n g) (ho : IsOpen Ω) :
    AtB Ω x n (fun y => f y + g y) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,he'⟩ := hg
    exact ⟨_,ha.add hb,(he.and he').mono fun _ ht hy => congrArg₂ (·+·) (ht.1 hy) (ht.2 hy)⟩
  | succ n ih =>
    rw [AtB]
    refine ⟨ih h.down hg.down,(h.diff.and hg.diff).mono fun _ hh hy =>
      (hh.1 hy).add (hh.2 hy),fun i => (ih (h.coord i) (hg.coord i)).congr ho ?_⟩
    filter_upwards [h.diff,hg.diff] with y hy hz hy'
    change D (f + g) _ _ = _
    rw [D,D,D,((hy hy').hasFDerivAt.add (hz hy').hasFDerivAt).fderiv]
    rfl

lemma times (h : AtB Ω x n f) (hg : AtB Ω x n g) (ho : IsOpen Ω) :
    AtB Ω x n (fun y => f y * g y) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨a,ha,he⟩ := h
    obtain ⟨b,hb,he'⟩ := hg
    exact ⟨_,ha.mul hb,(he.and he').mono fun _ ht hy => congrArg₂ (·*·) (ht.1 hy) (ht.2 hy)⟩
  | succ n ih =>
    rw [AtB]
    refine ⟨ih h.down hg.down,(h.diff.and hg.diff).mono fun _ hh hy =>
      (hh.1 hy).mul (hh.2 hy),fun i =>
      ((ih h.down (hg.coord i)).plus (ih hg.down (h.coord i)) ho).congr ho ?_⟩
    filter_upwards [h.diff,hg.diff] with y hy hz hy'
    change D (f * g) _ _ = _
    simp [D,((hy hy').hasFDerivAt.mul (hz hy').hasFDerivAt).fderiv]

end AtB

end Corner.Up

