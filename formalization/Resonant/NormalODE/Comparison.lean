module
public import Resonant.NormalODE.Barrier

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {Q : X → Line} {R C D τ : ℝ}

def Rises (O : Set X) (σ : ℝ) (Q : X → Line) :=
  ∀ K ⊆ O, IsCompact K → ∀ᶠ t in atTop, ∀ x ∈ K, t+1 ≤ Q x (σ*t)

def Equation (O : Set X) (Q F U : X → Line) :=
  EqOn (rd U 2) (Q * U - F) O

lemma amplitude (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u)
    (hC : 0 < C) (hz : |u (σ*R)| ≤ C*R^m) (hσ : Side σ)
    (hr : ∀ t, R ≤ t → 2 < t ∧ iteratedDeriv 2 (step m) t ≤ t^m)
    (he : ∀ t, iteratedDeriv 2 u t = V t * u t - f t)
    (hv : ∀ t, R ≤ t → t+1 ≤ V (σ*t)) (hf : ∀ t, R ≤ t → |f (σ*t)| ≤ C*t^(m+1))
    (ht : R ≤ t) : |u (σ*t)| ≤ C*t^m := by
  have hτ (τ : ℝ) (ha : Side τ) : τ*u (σ*t) ≤ C*t^m := by
    let g : Line := fun s => τ * u (σ*s)
    have hg : ContDiff ℝ 2 g := contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id))
    have hg' (s) : |g s| = |u (σ*s)| := by simp [g,abs_mul,ha.abs]
    have hp : PolynomialGrowth g := by
      obtain ⟨D,hD,k,hk⟩ := hu
      refine ⟨D,hD,k,fun s => ?_⟩
      rw [hg']
      simpa only [abs_mul,hσ.abs,one_mul] using hk (σ*s)
    have hi : g R ≤ C*R^m := (le_abs_self _).trans ((hg' R).le.trans hz)
    apply power_bound hg hp hC hi hr _ t ht
    intro s h
    rcases le_total (g s) 0 with h'|h'
    · exact Or.inr h'
    left
    have hd : iteratedDeriv 2 g s = V (σ*s)*g s - τ*f (σ*s) := by
      unfold g
      simp only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hs,sq,hσ.sq,
        he,one_mul]
      ring
    rw [hd]
    refine sub_le_sub (mul_le_mul_of_nonneg_right (hv _ h) h') ?_
    exact (le_abs_self _).trans (by rw [abs_mul,ha.abs,one_mul]; exact hf _ h)
  exact abs_le'.mpr ⟨by simpa using hτ 1 (Or.inr rfl),by simpa using hτ (-1) (Or.inl rfl)⟩

lemma Equation.size (he : Equation O Q F U) (hσ : Side σ) (hr : Rises O σ Q)
    (hf : Size O σ m F) (hs : Reg O U) (hu : ∀ x ∈ O, PolynomialGrowth (U x)) :
    Size O σ (m-1) U := by
  intro K hk hc
  obtain ⟨C,hC,hf⟩ := hf K hk hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((step_compare (m-1)).and ((hr K hk hc).and hf))
  have hr0 : 0 < R := by linarith [(hR R le_rfl).1.1]
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => U x (σ*R)) K from
      fun x hx => (hs.at_s (hk hx) _).continuousAt.continuousWithinAt)
  let B := max C (D/R^(m-1))
  have hb : 0 < B := lt_max_of_lt_left hC
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop R] with t ht x hx
  have hv : |U x (σ*R)| ≤ B*R^(m-1) :=
    (hD x hx).trans ((div_le_iff₀ (by positivity)).mp (le_max_right _ _))
  refine amplitude (f := F x) (V := Q x) ((hs.slice (hk hx)).of_le (by simp)) (hu x (hk hx))
    hb hv hσ (fun s h => (hR _ h).1) (congrFun (he (hk hx)))
    (fun s h => (hR s h).2.1 x hx) ?_ ht
  intro s h
  rw [sub_add_cancel]
  have hs0 := hr0.trans_le h
  exact ((hR s h).2.2 x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

def shifted (V : Line) (p : X → ℝ) : X → Line := fun x t => 2*V t+p x

lemma shifted_rises (hV : Matched V) (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x)
    (hσ : Side σ) : Rises O σ (shifted V p) := by
  intro K hk hc
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn p K from fun x hx => (hp x (hk hx)).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,h⟩ := hV.2.2
  filter_upwards [eventually_ge_atTop (2*C+D+1),eventually_gt_atTop (0:ℝ)] with t ht ht0 x hx
  have hl := (abs_le.mp (h (σ*t))).1
  rw [hσ.arg ht0.le] at hl
  unfold shifted
  linarith [(abs_le.mp (show |p x| ≤ D from hD x hx)).1]

end Corner.NormalODE
