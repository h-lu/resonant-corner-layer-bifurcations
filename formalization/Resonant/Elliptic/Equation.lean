module
public import Resonant.Physical.Space
public import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder
public import TauCeti.Analysis.PDE.EnergyForm.Restriction

/-! Estimates for divergence-form equations on an open set. The zeroth
order coefficient is allowed to change sign. -/
@[expose] public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}

abbrev W (O : Opens (E N)) := W1p volume O 2
abbrev W₀ (O : Opens (E N)) := W1p0 volume O 2
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
abbrev Coeff (N : ℕ) := E N → Mat N

def Equation {O : Opens (E N)} (A : Coeff N) (V : Field N) (u : W O) :=
  ∀ v : W₀ O, energyFormH1 A 0 V u (v : W O) = 0

structure Bounds (O : Opens (E N)) (A : Coeff N) (V : Field N) : Prop where
  elliptic : ∃ l L, UniformlyEllipticOn (O : Set (E N)) A l L
  meas : AEStronglyMeasurable A (volume.restrict (O : Set (E N)))
  mass : AEStronglyMeasurable V (volume.restrict (O : Set (E N)))
  bound : ∃ C, ∀ x ∈ O, ‖V x‖ ≤ C
  lip : ∃ K, LipschitzOnWith K (fun x => matrixBilinearForm (A x)) (O : Set (E N))

variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}

lemma Equation.neg (h : Equation A V u) : Equation A V (-u) := by
  intro v
  rw [energyFormH1_neg_left,h v,neg_zero]

lemma Bounds.lp (h : Bounds O A V) : MemLp V ⊤ (volume.restrict (O : Set (E N))) := by
  obtain ⟨C,hC⟩ := h.bound
  refine memLp_top_of_bound h.mass C ?_
  filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
  exact hC x hx

lemma Bounds.integrand (h : Bounds O A V) :
    MemLp (fun x => energyIntegrand (A x) ((0 : E N → E N) x) (V x))
      ⊤ (volume.restrict (O : Set (E N))) := by
  obtain ⟨l,L,hell⟩ := h.elliptic
  obtain ⟨C,hC⟩ := h.bound
  rw [uniformlyEllipticOn_iff] at hell
  exact memLp_energyIntegrand_of_bounds (Omega := O) (beta := 0) (hell.1.le.trans hell.2.1)
    h.meas aestronglyMeasurable_zero h.mass (fun _ hx => (hell.2.2 hx).2)
    (by simp) hC

lemma Bounds.noMass (h : Bounds O A V) : Bounds O A 0 :=
  ⟨h.elliptic,h.meas,aestronglyMeasurable_zero,⟨0,by simp⟩,h.lip⟩

lemma Bounds.int_grad (h : Bounds O A V) (u v : W O) :
    Integrable (fun x => matrixBilinearForm (A x) (W1p.gradient v x) (W1p.gradient u x))
      (volume.restrict (O : Set (E N))) := by
  simpa using integrable_energyIntegrand_jetField (a := A) (b := 0) (c := 0)
    h.noMass.integrand u v

lemma Bounds.int_lower (h : Bounds O A V) (u v : W O) :
    Integrable (fun x => V x * W1p.value u x * W1p.value v x) (volume.restrict (O : Set (E N))) :=
  (show MemLp (fun x => V x * W1p.value u x) 2 (volume.restrict (O : Set (E N))) from
    h.lp.mul (Lp.memLp _)).integrable_mul (Lp.memLp _)

lemma Bounds.split (h : Bounds O A V) (u v : W O) :
    energyFormH1 A 0 V u v = energyFormH1 A 0 0 u v +
      ∫ x in (O : Set (E N)), V x * W1p.value u x * W1p.value v x := by
  rw [energyFormH1_zero_zero_eq_setIntegral,← integral_add (h.int_grad u v) (h.int_lower u v),
    energyFormH1_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp)

lemma source (h : Bounds O A V) (hu : Equation A V u) (v : W₀ O) :
    energyFormH1 A 0 0 u (v : W O) = ∫ x in (O : Set (E N)),
      -(V x * W1p.value u x) * W1p.value (v : W O) x := by
  have hh := hu v
  rw [h.split,add_eq_zero_iff_eq_neg,← integral_neg] at hh
  simpa only [neg_mul] using hh

lemma local_upper [Nonempty (Fin N)] (h : Bounds O A V) (hu : Equation A V u)
    (hr : ball x r ⊆ (O : Set (E N))) :
    ∃ C : ℝ, ∀ᵐ y ∂volume.restrict (ball x (r/2)), W1p.value u y ≤ C := by
  obtain ⟨l,L,hell⟩ := h.elliptic
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,_,hD⟩ := exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    (ι := Fin N) (mu := volume) (lam := l) (Lam := L)
  exact ⟨_,hD (u := u) (b := 0) (beta := 0) hell h.meas aestronglyMeasurable_zero h.mass
    (by simp) hC (fun v _ => (hu v).le) hr⟩

lemma local_bounded [Nonempty (Fin N)] (h : Bounds O A V) (hu : Equation A V u)
    (hp : 0 < r) (hr : ball x r ⊆ (O : Set (E N))) :
    ∃ C : ℝ, ∀ᵐ y ∂volume.restrict (ball x (r/2)), ‖W1p.value u y‖ ≤ C := by
  obtain ⟨C,hC⟩ := local_upper h hu hr
  obtain ⟨D,hD⟩ := local_upper h hu.neg hr
  refine ⟨max C D,?_⟩
  filter_upwards [hC,hD,(W1p.value_neg_ae u).filter_mono
    (ae_mono (Measure.restrict_mono ((ball_subset_ball (half_le_self hp.le)).trans hr) le_rfl))] with y h₁ h₂ he
  rw [he,Pi.neg_apply] at h₂
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [le_max_left C D,le_max_right C D]

end Corner.Elliptic
