module
public import Resonant.SliceForm.Vector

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

def loss (K δ : ℝ) := 2*K/δ + 3*K

lemma algebra {x y z m n p b : ℝ} (hk : 0 < K) (hδ : 0 < δ)
    (hs : 2*K/δ * h^2 ≤ 1/4) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hb : 0 ≤ b)
    (ha : b ≤ 8 * (x + y + z)) (hc : z ≤ 2*K*h^2*m) (hp : p^2 ≤ b*K*n) :
    y/2 - δ*n - loss K δ * h^2 * (x+m) ≤ 3/4*y + -h*p - z := by
  have he : (-h*p)^2 ≤ (h^2*b*K)*n := by
    rw [mul_pow,neg_sq]
    exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by ring)
  have hi := RayForm.young hδ (by positivity) hn he
  have hj : h^2*b*K/(4*δ) ≤ (2*K/δ * h^2)*(x+y+z) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (sq_nonneg h)) hk.le) (by positivity)).trans_eq ?_
    ring
  unfold loss
  linarith only [hi,hj,mul_le_mul_of_nonneg_right hs (add_nonneg hy hz),hc,
    show 0 ≤ 3*K*h^2*x by positivity,show 0 ≤ (2*K/δ)*h^2*m by positivity,
    show 0 ≤ K*h^2*m by positivity]

lemma inside (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ D) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ)
    (hA : 1/2 ≤ amount v d χ h y)
    (hL : Sized d (fun r => ‖left v d χ h y r‖) K)
    (hR : Sized d (fun r => ‖right v d χ h y r‖) K)
    (hk : 0 < K) (hδ : 0 < δ) (hs : 2*K/δ * h^2 ≤ 1/4) :
    let u := rest T D v χ h ψ
    size d (field d h y u) / 2 - δ * mass d y (trace d y u) -
      loss K δ * h^2 * (size d (field d h y ψ) + mass d y (trace d y ψ)) ≤
        dot d (field d h y ψ) (field d h y u) := by
  intro u
  have h₀ := hl.1 hy
  have hu : ClassicalField d u := rest_reg hv hd T hl hc hh hψ
  let b := amplitude v d χ h ψ y
  let e := h • tang d y (amplitude v d χ h ψ)
  let Z := fun r => (h * b) • left v d χ h y r
  have hx := field_cont (h := h) hd h₀ hψ
  have hy' := field_cont (h := h) hd h₀ hu
  have hz : ContinuousOn Z (window d) :=
    (continuousOn_const (c := h*b)).smul (left_cont (h := h) hv hd h₀ hc)
  have ht : ContinuousOn (shape v d χ h y) (window d) := (shape_cont hv hc).continuousOn
  have he : ∀ r ∈ window d, field d h y ψ r =
      field d h y u r + shape v d χ h y r • e + Z r :=
    fun _ hr => split hv hd T hl hy hc hh hψ hr
  have hb := slope_bound hx hy' hz ht hA he
  have hi := lower_dot hx hy' hz ht he
  have hc' : size d Z ≤ 2*K*h^2*mass d y (trace d y ψ) := by
    refine (left_size hL (h*b)).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (amplitude_le hv hd h₀ hc hh hψ hA) (sq_nonneg h)) hk.le).trans_eq ?_
    ring
  have hp := right_pair hd h₀ hu (right_cont hv hd h₀ hc) hR e
  rw [cross_zero hv hd T hl hy hc hh hψ e] at hi
  exact (algebra hk hδ hs (size_nonneg ..) (size_nonneg ..) (size_nonneg ..)
    (mass_nonneg hd h₀ _) (mass_nonneg hd h₀ _) (sq_nonneg _) hb hc' hp).trans hi



lemma estimate (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cutoff χ d.r₀ a) (hδ : 0 < δ) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ ψ, ClassicalField d ψ →
      let u := rest T D v χ h ψ
      size d (field d h y u) / 2 - δ * mass d y (trace d y u) -
        K * h^2 * (size d (field d h y ψ) + mass d y (trace d y ψ)) ≤
          dot d (field d h y ψ) (field d h y u) := by
  obtain ⟨K,hk,hb⟩ := both hv hd hc
  have hp : 0 < loss K δ := by unfold loss; positivity
  refine ⟨loss K δ,hp,?_⟩
  have ht : Tendsto (fun h => 2*K/δ * h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).pow 2).const_mul (2*K/δ))
  filter_upwards [self_mem_nhdsWithin,uniform_amount hv hd hc,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with h hh hA hs y hy ψ hψ
  have hh' : 0 < h := hh
  by_cases ho : y ∈ D
  · obtain ⟨hL,hR⟩ := hb _ hh' _ hy
    exact inside hv hd T hl ho hc.cut hh' hψ (hA _ hy) hL hR hk hδ (le_of_lt hs)
  intro u
  have he : dot d (field d h y ψ) (field d h y u) = size d (field d h y u) :=
    setIntegral_congr_fun measurableSet_Icc fun _ hr => by
      rw [away hv hd T hl hy ho hc.cut hh' hψ hr,real_inner_self_eq_norm_sq]
  rw [he]
  have hm := mass_nonneg hd hy (trace d y ψ)
  have hs' := size_nonneg d (field d h y ψ)
  refine (sub_le_self _ (by positivity)).trans ?_
  exact (sub_le_self _ (mul_nonneg hδ.le (mass_nonneg hd hy _))).trans
    (half_le_self (size_nonneg ..))


end Corner.SliceForm
