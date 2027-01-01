module
public import Resonant.PulseScale.Weak
public import Resonant.Reference.Region

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open  RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}

lemma raise_order (ho : IsOpen O) (hy : NormalODE.Symbol O 1 m Y) (j : ℕ) :
    NormalODE.Symbol O 1 (j+m) ((time (E N))^j * Y) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    rw [pow_succ',mul_assoc,show ((j+1:ℕ):ℤ)+m = 1+(j+m) by omega]
    exact (time_bound ho (Or.inr rfl)).mul ih ho

lemma scan_weak (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hr : Smooth O ρ)
    (hb : 0 < b) (hs : ∀ x ∈ K, 0 ≤ ρ x) (hy : NormalODE.Symbol O 1 m Y) :
    Weak K ρ (-b * m) (scan b ρ Y) := by
  let j := (-m).toNat
  let i := m.toNat
  have he : (j:ℤ)+m = i := by unfold i j; omega
  have hz := raise_order ho hy j
  rw [he] at hz
  have ht := scan_nat ho hk hc hr hb (Or.inr rfl) (by simpa using hs) hz
  have hv := (hpwr_est K b (b*j)).mul ht
  have he' : (j:ℝ) + m = i := by exact_mod_cast he
  rw [show b*j + -b*i = -b*(m:ℝ) by rw [← he']; ring] at hv
  refine ⟨j,(hv.congr (near_on (subset_univ _) isOpen_univ fun h hh x _ => ?_)).size⟩
  have hh' := Real.rpow_pos_of_pos hh b
  simp only [hpwr,scan,sample,Pi.mul_apply,Pi.pow_apply,fixed,time,
    Real.rpow_mul_natCast hh.le,div_pow,← mul_assoc,mul_div_cancel₀ _ (pow_pos hh' j).ne']

/-- Power losses in the normal variable suffice even when the sample lies
in the transition zone near zero. -/
lemma scan_slow (ho : IsOpen O) (hk : K ⊆ O) (hc : IsCompact K) (hr : Smooth O ρ)
    (hb : 0 < b) (hs : ∀ x ∈ K, 0 ≤ ρ x) (hy : NormalODE.Symbol O 1 m Y) :
    Slow K ρ (-b * m) (scan b ρ Y) := by
  have hρ := (fixed_est hc (p := ρ) fun _ hx => hr _ (hk hx)).size
  intro k
  induction k generalizing m Y with
  | zero => exact ⟨scan_nice hk hr hy.reg _,scan_weak ho hk hc hr hb hs hy⟩
  | succ k ih =>
    refine ⟨ih hy,fun o => ?_⟩
    cases o with
    | none =>
      have he := (time_bound ho (Or.inr rfl)).mul (hy.line 1) ho
      rw [Nat.cast_one,show (1:ℤ)+(m-1) = m by omega] at he
      have ht := (of_stage (const_est K 0 (-b) k)).mul (ih he) hρ
      rw [zero_add] at ht
      exact ht.congr (near_on hk ho fun _ hh _ hx => (scan_log hy.reg hx hh b).symm)
    | some i =>
      have hp := fixed_est hc (p := df ρ (RefBuild.axis i)) fun _ hx =>
        NormalODE.SmoothOn.dir hr _ _ (hk hx)
      have ht := (of_stage ((hpwr_est K 0 (-b)).mul hp k)).mul (ih (hy.line 1)) hρ
      have hu := (ih (hy.dir ho (RefBuild.axis i))).add (ht.lower (by push_cast; linarith)) hρ
      exact hu.congr (near_on hk ho fun _ hh _ hx => (scan_space hr hy.reg hx hh _ _).symm)


end Corner.PulseScale
