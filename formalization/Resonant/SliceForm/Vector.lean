module
public import Resonant.SliceForm.Coefficients

@[expose] public noncomputable section
namespace Corner.SliceForm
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
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

def size (d : Data N) (X : ℝ → E N) := ∫ r in window d, ‖X r‖^2

def dot (d : Data N) (X Y : ℝ → E N) := ∫ r in window d, ⟪X r,Y r⟫

lemma size_nonneg (d : Data N) (X : ℝ → E N) : 0 ≤ size d X :=
  integral_nonneg fun _ => sq_nonneg _

lemma sized_norm (hx : ContinuousOn X (window d)) :
    Sized d (fun r => ‖X r‖) (size d X) := ⟨hx.norm,le_rfl⟩

lemma slope_bound (hx : ContinuousOn X (window d)) (hy : ContinuousOn Y (window d))
    (hz : ContinuousOn Z (window d)) (hs : ContinuousOn S (window d))
    (ha : 1/2 ≤ ∫ r in window d, S r ^ 2)
    (he : ∀ r ∈ window d, X r = Y r + S r • e + Z r) :
    ‖e‖^2 ≤ 8 * (size d X + size d Y + size d Z) := by
  have hi := ((sized_norm hx).add (sized_norm hy)).add (sized_norm hz)
  have ht := hi.dom (f := fun r => ‖e‖ * S r) (continuousOn_const.mul hs) (by
    intro r hr
    rw [abs_mul,abs_norm,mul_comm,← Real.norm_eq_abs,← norm_smul]
    have hd : S r • e = X r - Y r - Z r := by rw [he _ hr]; abel
    rw [hd]
    exact (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans (le_abs_self _)))
  have hu := ht.bound
  simp only [mul_pow,integral_const_mul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left ha (sq_nonneg ‖e‖),size_nonneg d Z]

lemma young_inner (x y : E N) : -(‖x‖^2 + ‖y‖^2/4) ≤ ⟪x,y⟫ := by
  have he := (neg_le_abs ⟪x,y⟫).trans (abs_real_inner_le_norm x y)
  nlinarith only [he,sq_nonneg (‖x‖-‖y‖/2)]

lemma lower_dot (hx : ContinuousOn X (window d)) (hy : ContinuousOn Y (window d))
    (hz : ContinuousOn Z (window d)) (hs : ContinuousOn S (window d))
    (he : ∀ r ∈ window d, X r = Y r + S r • e + Z r) :
    3/4 * size d Y + (∫ r in window d, S r * ⟪e,Y r⟫) - size d Z ≤ dot d X Y := by
  have hi : IntegrableOn (fun r => ‖Y r‖^2) (window d) := win_int (hy.norm.pow 2)
  have hj : IntegrableOn (fun r => ‖Z r‖^2) (window d) := win_int (hz.norm.pow 2)
  have hk : IntegrableOn (fun r => S r * ⟪e,Y r⟫) (window d) :=
    win_int (hs.mul (continuousOn_const.inner (𝕜 := ℝ) hy))
  have hl : ContinuousOn (fun r => 3/4 * ‖Y r‖^2 + S r * ⟪e,Y r⟫ - ‖Z r‖^2) (window d) :=
    ((continuousOn_const.mul (hy.norm.pow 2)).add
      (hs.mul (continuousOn_const.inner (𝕜 := ℝ) hy))).sub (hz.norm.pow 2)
  have hm : IntegrableOn (fun r => 3/4 * ‖Y r‖^2 + S r * ⟪e,Y r⟫) (window d) :=
    (hi.const_mul _).add hk
  rw [size,size,dot,← integral_const_mul,← integral_add (hi.const_mul _) hk,
    ← integral_sub hm hj]
  apply win_mono hl (hx.inner (𝕜 := ℝ) hy)
  intro r hr
  rw [he _ hr,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left]
  linarith only [young_inner (Z r) (Y r)]



lemma right_pair (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u)
    (hc : ContinuousOn X (window d)) (hx : Sized d (fun r => ‖X r‖) K) (e : E N) :
    (∫ r in window d, val d y u r * ⟪e,X r⟫)^2 ≤ ‖e‖^2 * K * mass d y (trace d y u) := by
  have hi : Sized d (fun r => ⟪e,X r⟫) (‖e‖^2 * K) := by
    apply (hx.scale ‖e‖).dom (continuousOn_const.inner (𝕜 := ℝ) hc)
    intro r _
    exact (abs_real_inner_le_norm e (X r)).trans (le_abs_self _)
  simp_rw [mul_comm (val d y u _)]
  exact square_pair hd hy hi (trace_local hd hy hu).cont

lemma left_size (hx : Sized d (fun r => ‖X r‖) K) (c : ℝ) :
    size d (fun r => c • X r) ≤ c^2 * K := by
  simpa only [size,norm_smul,Real.norm_eq_abs,sq_abs] using (hx.scale |c|).bound


end Corner.SliceForm
