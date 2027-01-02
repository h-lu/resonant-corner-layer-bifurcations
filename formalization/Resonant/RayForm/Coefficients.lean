module
public import Resonant.RayForm.Bounds

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
def logarithmic (d : Data N) (y : E N) (r : ℝ) := deriv (halfJac d y) r / halfJac d y r

lemma log_cont (hd : Geometry d) (hy : y ∈ d.surface) :
    ContinuousOn (logarithmic d y) (window d) := by
  have hf : Local d (halfJac d y) := fun _ ht => (half_reg hd hy ht).of_le (by decide)
  exact hf.slope.div hf.cont fun _ ht => (half_pos hd hy ht).ne'

lemma log_bound (hd : Geometry d) (hy : y ∈ d.surface) (hb : JacBound d C)
    (r : ℝ) (hr : r ∈ window d) : |logarithmic d y r| ≤ C := by
  rw [logarithmic,abs_div,abs_of_pos (half_pos hd hy hr),div_le_iff₀ (half_pos hd hy hr)]
  exact hb.radial hd hy hr

def zeroth (v : Normal) (d : Data N) (U : Family N) (χ : Line) (h : ℝ)
    (y : E N) (r : ℝ) :=
  residual v d U χ h y r - logarithmic d y r * (h * deriv (shape v d χ h y) r)

def first (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (r : ℝ) :=
  logarithmic d y r * shape v d χ h y r

structure Bounds (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) (χ : Line)
    (K h : ℝ) : Prop where
  pos : 0 < K
  left : ∀ y ∈ D, Sized d (zeroth v d U χ h y) K
  right : ∀ y ∈ D, Sized d (first v d χ h y) K

lemma bounds (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Bounds v d D U χ K h := by
  obtain ⟨W,he⟩ := hu.2.2.2.1
  obtain ⟨M,_,hj⟩ := jets he
  obtain ⟨c,_,C,_,H,_,h₁⟩ := Virial.control hd hu
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨J,hJ⟩ := jac_bound hd
  obtain ⟨A,_,hA⟩ := cut_deriv hc.cut
  obtain ⟨L,_,hL⟩ := cut_twice hc.cut
  let K := 2*(cost v B C M A L + J^2*(2*(A^2 * 1 + 1^2*(B^2*total (deriv v.φ)))))
  let R := max 1 (max K (J^2*1))
  have hp : 0 < R := lt_max_of_lt_left one_pos
  refine ⟨R,hp,?_⟩
  filter_upwards [hj,h₁] with h hj hu
  refine ⟨hp,fun y hy => ?_,fun y hy => ?_⟩
  · exact ((residual_bound hv hl he hu hj hb hy hc hA hL).sub
      ((slope_bound hv hd (hl.1 hy) hc hu.short hb hA).mul (log_cont hd (hl.1 hy))
        (log_bound hd (hl.1 hy) hJ))).mono (le_max_of_le_right (le_max_left ..))
  exact ((shape_bound hv hd (hl.1 hy) hc hu.pos).mul (log_cont hd (hl.1 hy))
    (log_bound hd (hl.1 hy) hJ)).mono (le_max_of_le_right (le_max_right ..))


end Corner.RayForm
