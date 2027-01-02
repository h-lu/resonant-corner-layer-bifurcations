module
public import Resonant.ShellCube.Sup

@[expose] public noncomputable section
namespace Corner.ShellCube
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}
open ShellPerturb
variable {A₀ : ℝ} {y₀ z₀ w₀ : X B}


lemma source_bound (hh : 0 < h) (hh' : h ≤ 1) (hb : |b| ≤ M)
    (hv : ‖V (h^3) z₀‖ ≤ C) :
    ‖V (h^3) z₀*y₀ + h • (b • y₀)‖ ≤ (C+M)*‖y₀‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hh.le,Real.norm_eq_abs,add_mul]
  exact add_le_add ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
    ((mul_le_of_le_one_left (by positivity) hh').trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

lemma uniform_bound {O : Set (E N)} (B : Base N) (hu : Reference v B.d O U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ b ψ, Mode B.d h (U h) b ψ → b ≤ 1 →
      h^(3*N)*‖sample B ψ‖ ≤ C := by
  obtain ⟨K,hK,hk⟩ := Away.s_estimate B
  obtain ⟨C,hC,hc⟩ := Away.bounded_reference B hu.2.2.1
  obtain ⟨c,_,M,hM,hm⟩ := Counting.lower B.ok hu.1 hu.2.2.1
  let A := C + (M+1)
  let a := 1/(2*K*A)
  have hA : 0 < A := by unfold A; positivity
  have ha : 0 < a := by unfold a; positivity
  have hw := Outside.omega_pos N
  refine ⟨2 / (a^N*Real.sqrt (omega N)),by positivity,?_⟩
  filter_upwards [(small_radius ha).eventually hk,hc,hm,RefBuild.small,Zoom.smoothN hu.1]
    with h hk hc hm hh hs b ψ hp hb
  have hl : -M ≤ b := mode_floor B.ok hh.1 hs.1 hp (fun x hx => by
    have he := mul_nonneg hm.small.le (zero_le_one.trans (Counting.weight_ge hh.1 B.d x))
    linarith [hm.low x hx])
  have hv := (hc _ (read_sample B (classical_cont hs.1))).2
  have hg := Acts.iff_eq.mp (sample_acts B hh.1 hs.1 hp)
  have ht : K*a*A ≤ 1/2 := le_of_eq (by unfold a; field_simp)
  exact absorb hh.1 ha hK ht hg (by rw [measured B (classical_cont hp.1),unit hp])
    (source_bound hh.1 hh.2.le (show |b| ≤ M+1 from abs_le.mpr ⟨by linarith,by linarith⟩) hv)
    (hk _)

lemma uniform_sup {O : Set (E N)} (hd : Geometry d) (hu : Reference v d O U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ b ψ, Mode d h (U h) b ψ → b ≤ 1 →
      SupLE d ψ (C/h^(3*N)) := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨C,hC,he⟩ := uniform_bound B hu
  refine ⟨C,hC,?_⟩
  filter_upwards [he,RefBuild.small] with h hh hp b ψ hm hb x hx
  rw [le_div_iff₀ (pow_pos hp.1 _),mul_comm]
  exact (mul_le_mul_of_nonneg_left (sup_sample B (classical_cont hm.1) x hx)
    (pow_nonneg hp.1.le _)).trans (hh _ _ hm hb)


end Corner.ShellCube
