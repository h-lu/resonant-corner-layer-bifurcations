module
public import Resonant.Annulus.Lap
public import Resonant.Annulus.Budget
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

lemma Terms.delta (q : Terms p) (hd : Geometry d) (i k l : ℕ) (h : ℝ) :
    SquareJet d (fun u x => logD l (fun t => deltaTail p d i u t x) h) k
      (|h| * (cost N * rest p (k+2) i)) := by
  rw [delta_eq]
  refine square_of_affine hd (fun _ hu _ _ =>
    contDiffAt_const.smul (lap_reg (q.tail_reg hu i)).contDiffAt) ?_ ?_
  · intro u hu x _
    have hr := lap_reg (q.tail_reg hu i)
    rw [iteratedFDeriv_const_smul_apply (hr.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((lap_jet (q.tail_reg hu i) x k).trans
      (mul_le_mul_of_nonneg_left (q.tail_jet hu (k+2) i x) (cost_nn _))) (abs_nonneg _)
  intro u w hu hw t
  rw [q.tail_move hu hw,lap_affine (q.tail_reg hu i) (q.tail_reg hw i),smul_add,smul_comm h t]

lemma square_mono {G : Controls → Field N} (ha : SquareJet d G k a) (he : a ≤ b) :
    SquareJet d G k b := by
  intro u hu
  obtain ⟨hr,hb,hv⟩ := ha u hu
  refine ⟨hr,fun x hx => (hb x hx).trans he,fun w hw => ?_⟩
  obtain ⟨v,hv,hw⟩ := hv w hw
  exact ⟨v,hv,fun x hx => (hw x hx).trans he⟩

lemma Budget.delta (q : Budget p n ε) (hd : Geometry d) (hh : Down p.H) (k l : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareJet d (fun u x => logD l (fun t => deltaTail p d (i+1) u t x) h) k
        (C * p.H i^(3*(p.J+i))) := by
  have hc := cost_nn N
  refine ⟨4*cost N+1,by positivity,?_⟩
  filter_upwards [q.fast hh (k+2),hh.2.2.eventually (Iic_mem_nhds zero_lt_one)] with i hi he h ht
  have hp := hh.1 i
  have hz := pow_pos hp (3*(p.J+i))
  have hv : |h| ≤ 2 := by
    rw [abs_of_pos ((half_pos hp).trans_le ht.1)]
    exact ht.2.trans (mul_le_of_le_one_right (by norm_num) he)
  apply square_mono (q.terms.delta hd (i+1) k l h)
  calc
    _ ≤ |h| * (cost N * (2*p.H i^(3*(p.J+i)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hc) (abs_nonneg _)
    _ ≤ 2 * (cost N * (2*p.H i^(3*(p.J+i)))) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ _ := by linarith


end Corner.Annulus
