module
public import Resonant.Reference.Borel
public import Resonant.Away.Directional

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

lemma norm_est (hf : ∀ a : ℝ, Est K L a f) (j : ℕ) (a : ℝ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f h) x‖ ≤ C*h^a := by
  induction j generalizing f with
  | zero =>
    simpa only [Size,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hf a).size
  | succ j ih =>
    have hv (i : Fin N) (b : ℝ) : Est K L b (actD (some i) f) := by
      simpa only [cost,add_sub_cancel_right] using (hf (b+L)).act (some i)
    choose B hB he using fun i => ih (hv i)
    have h0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    refine ⟨1+∑ i, B i,by positivity,?_⟩
    filter_upwards [eventually_all.mpr he,(hf 0).smooth,small] with h hh hs ht x hx
    refine (Away.full_norm (at_x (hs _ hx)) j).trans ?_
    rw [add_mul,Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => hh i x hx).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)))

lemma Summed.flat (hf : Summed d F f) : ResidualFlat d f := by
  intro i
  have hu := fun a => (hf.error a).logs i
  constructor
  · filter_upwards [(hu 0).smooth] with h hh _
    exact ⟨fun _ hx => at_x (hh _ hx),fun _ _ => contDiffAt_const⟩
  intro j a _
  obtain ⟨C,hC,he⟩ := norm_est hu j a
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with h hh _ x hx
  rw [Pi.zero_apply,sub_zero]
  exact hh _ hx

end Corner.RefBuild
