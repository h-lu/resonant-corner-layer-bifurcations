module
public import Resonant.NormalODE.Commute

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}



/-- The line argument on one end is σt with t positive. Constants and
thresholds are uniform on a compact parameter set. -/
def Size (O : Set X) (σ : ℝ) (m : ℤ) (F : X → Line) :=
  ∀ K ⊆ O, IsCompact K → ∃ C > 0, ∀ᶠ t in atTop, ∀ x ∈ K, |F x (σ*t)| ≤ C*t^m

def Rates (O : Set X) (σ : ℝ) (m : ℤ) (F : X → Line) : ℕ → Prop
  | 0 => Size O σ m F
  | n+1 => Size O σ m F ∧ ∀ e : X, Rates O σ m (pd F e) n

structure Order (O : Set X) (σ : ℝ) (m : ℤ) (F : X → Line) : Prop where
  reg : Reg O F
  rates : ∀ n, Rates O σ m F n

def Symbol (O : Set X) (σ : ℝ) (m : ℤ) (F : X → Line) :=
  ∀ j : ℕ, Order O σ (m-j) (rd F j)

def Both (O : Set X) (m : ℤ) (F : X → Line) :=
  ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → Symbol O σ m F

def Schwartz (O : Set X) (F : X → Line) := ∀ m : ℤ, Both O m F

section
omit [NormedSpace ℝ X]
lemma Size.add (h : Size O σ m F) (g : Size O σ m G) : Size O σ m (F+G) := by
  intro K hs hc
  obtain ⟨C,hC,h1⟩ := h K hs hc
  obtain ⟨D,hD,h2⟩ := g K hs hc
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h1,h2] with t ht ht' x hx
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (ht x hx) (ht' x hx))

lemma Size.mul (h : Size O σ m F) (g : Size O σ n G) : Size O σ (m+n) (F*G) := by
  intro K hs hc
  obtain ⟨C,hC,h1⟩ := h K hs hc
  obtain ⟨D,hD,h2⟩ := g K hs hc
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h1,h2,eventually_gt_atTop (0:ℝ)] with t ht ht' hp x hx
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,zpow_add₀ hp.ne',mul_mul_mul_comm]
  exact mul_le_mul (ht x hx) (ht' x hx) (abs_nonneg _) (by positivity)

lemma Size.mono (h : Size O σ m F) (hm : m ≤ n) : Size O σ n F := by
  intro K hs hc
  obtain ⟨C,hC,h1⟩ := h K hs hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h1,eventually_ge_atTop (1:ℝ)] with t ht ht' x hx
  exact (ht x hx).trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ ht' hm) hC.le)

end

lemma Rates.size (h : Rates O σ m F i) : Size O σ m F := by
  cases i with
  | zero => exact h
  | succ => exact h.1

lemma Rates.down (h : Rates O σ m F (i+1)) : Rates O σ m F i := by
  induction i generalizing F with
  | zero => exact h.1
  | succ i ih => exact ⟨h.1,fun e => ih (h.2 e)⟩

lemma Rates.congr (h : Rates O σ m F i) (ho : IsOpen O) (he : EqOn G F O) :
    Rates O σ m G i := by
  have hs : Size O σ m G := by
    intro K hk hc
    obtain ⟨C,hc',h⟩ := h.size K hk hc
    exact ⟨C,hc',h.mono fun t ht x hx => he (hk hx) ▸ ht x hx⟩
  induction i generalizing F G with
  | zero => exact hs
  | succ i ih =>
    refine ⟨hs,fun e => ?_⟩
    have h₁ : EqOn (pd G e) (pd F e) O := by
      intro x hx
      ext t
      have hh : (fun y => G y t) =ᶠ[𝓝 x] fun y => F y t :=
        (ho.eventually_mem hx).mono (fun y hy => congrFun (he hy) t)
      exact DFunLike.congr_fun hh.fderiv_eq e
    refine ih (h.2 e) h₁ ?_
    intro K hk hc
    obtain ⟨C,hC,h'⟩ := (Rates.size (h.2 e)) K hk hc
    exact ⟨C,hC,h'.mono fun t ht x hx => h₁ (hk hx) ▸ ht x hx⟩

lemma Rates.mono (h : Rates O σ m F i) (hm : m ≤ n) : Rates O σ n F i := by
  induction i generalizing F with
  | zero => exact h.size.mono hm
  | succ i ih => exact ⟨h.size.mono hm,fun e => ih (h.2 e)⟩

lemma Order.mono (h : Order O σ m F) (hm : m ≤ n) : Order O σ n F :=
  ⟨h.reg,fun _ => (h.rates _).mono hm⟩

lemma Order.size (h : Order O σ m F) : Size O σ m F := (h.rates 0).size
lemma Order.dir (h : Order O σ m F) (e : X) : Order O σ m (pd F e) :=
  ⟨h.reg.dir e,fun n => (h.rates (n+1)).2 e⟩
lemma Symbol.order (h : Symbol O σ m F) : Order O σ m F := by
  simpa [rd_zero] using h 0
lemma Symbol.reg (h : Symbol O σ m F) : Reg O F := h.order.reg

lemma Symbol.mono (h : Symbol O σ m F) (hm : m ≤ n) : Symbol O σ n F :=
  fun _ => (h _).mono (by omega)


end Corner.NormalODE

