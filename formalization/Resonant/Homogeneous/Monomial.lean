module
public import Resonant.Angular.Result

@[expose] public noncomputable section
namespace Corner.Homogeneous
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

abbrev Index (N l : ℕ) := ↥((Finset.univ : Finset (Fin N)).finsuppAntidiag l)
def deg (σ : Fin N →₀ ℕ) := σ.sum fun _ n => n

def ev (N : ℕ) : MvPolynomial (Fin N) ℝ →ₗ[ℝ] Field N where
  toFun P x := MvPolynomial.aeval (fun i => x i) P
  map_add' P Q := by funext x; simp
  map_smul' c P := by funext x; simp

lemma injective (N : ℕ) : Function.Injective (ev N) := by
  intro P Q h
  apply MvPolynomial.funext
  intro x
  have he := congrFun h (WithLp.toLp 2 x)
  simp only [ev,LinearMap.coe_mk,AddHom.coe_mk,MvPolynomial.aeval_eq_eval] at he
  exact he

def mon (σ : Fin N →₀ ℕ) : Field N := ev N (MvPolynomial.monomial σ 1)

def space (N l : ℕ) := Submodule.span ℝ (range (fun i : Index N l => mon i.val))

instance finite (N l : ℕ) : FiniteDimensional ℝ (space N l) := by
  unfold space
  exact FiniteDimensional.span_of_finite ℝ (finite_range _)

lemma rank (N l : ℕ) : finrank ℝ (space N l) = Nat.choose (N+l-1) l := by
  have h := ((MvPolynomial.basisMonomials (Fin N) ℝ).linearIndependent.map'
    (ev N) (LinearMap.ker_eq_bot.mpr (injective N))).comp
      (fun i : Index N l => i.val) Subtype.val_injective
  rw [MvPolynomial.coe_basisMonomials] at h
  have ht : LinearIndependent ℝ (fun i : Index N l => mon i.val) := h
  rw [space,finrank_span_eq_card ht,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ,Fintype.card_fin]

lemma mon_mem (he : deg σ = l) : mon σ ∈ space N l := by
  refine Submodule.subset_span ⟨⟨σ,Finset.mem_finsuppAntidiag'.mpr
    ⟨he,Finset.subset_univ _⟩⟩,rfl⟩

lemma deg_val (i : Index N l) : deg i.val = l :=
  (Finset.mem_finsuppAntidiag'.mp i.property).1

lemma mon_zero : mon (0 : Fin N →₀ ℕ) = 1 := by
  funext x
  simp [mon,ev,MvPolynomial.aeval_eq_eval]

lemma deg_add (σ : Fin N →₀ ℕ) (i : Fin N) :
    deg (σ + Finsupp.single i 1) = deg σ + 1 := by
  unfold deg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

def coord (i : Fin N) : Field N := fun x => x i

lemma mon_add (σ : Fin N →₀ ℕ) (i : Fin N) : mon (σ + Finsupp.single i 1) = coord i * mon σ := by
  funext x
  simp [mon,ev,MvPolynomial.monomial_add_single,coord,mul_comm]


end Corner.Homogeneous
