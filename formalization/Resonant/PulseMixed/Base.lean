module
public import Resonant.PulseMixed.Transfer
public import Resonant.FirstTrace.Frame

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


open LogBounds
lemma log_smooth (he : ContDiffAt ℝ ∞ (Function.uncurry F) (h,x)) (l : ℕ) :
    ContDiffAt ℝ ∞ (logField l F h) x := by
  have hr : ContDiffAt ℝ ∞ (Function.uncurry F) (timeH h 0,x) := by
    simpa only [timeH,Real.exp_zero,mul_one] using he
  exact FirstTrace.section_inf (M := fun z : ℝ × E N => F (timeH h z.1) z.2)
    (t := 0) (x := x) (hr.comp (f := fun z : ℝ × E N => (timeH h z.1,z.2)) (0,x)
      (((time_smooth h).comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)) l

lemma ordinary (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (l k : ℕ) : ∃ C > 0, ∃ b : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Smooth B.d.closed (logField l U h) ∧ ∀ x ∈ B.d.closed,
        ‖iteratedFDeriv ℝ k (logField l U h) x‖ ≤ C*h^b := by
  let R : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩
  have ht : Tendsto (fun _ : ℝ => (0:ℝ)) R.l (𝓝 0) := tendsto_const_nhds
  have hj := (Mixed.reference (B := B) (R := R) hv hl hu ht l k).level l le_rfl
  have hs : ∀ᶠ h in R.l, Smooth B.d.closed (logField l U h) :=
    hu.1.mono fun _ hi x hx => log_smooth (hi.2 x hx) l
  obtain ⟨ε,he,hg⟩ := interval B hu.1
  have hr : ∀ᶠ h in R.l, Realizes B (logField l U h) (iteratedDeriv l (timeRef B U R h) 0) := by
    filter_upwards [R.down.eventually (Ioo_mem_nhdsGT he)] with h hi
    change h ∈ Ioo 0 ε at hi
    have hi' : timeH h 0 ∈ Ioo 0 ε := by simpa only [timeH,Real.exp_zero,mul_one] using hi
    have h₁ := log_real (h := h) (t := 0) (ref_repr hg hi') l
    rw [show timeH h 0 = h by simp [timeH]] at h₁
    exact h₁
  obtain ⟨A,⟨C,hC,b,hb⟩,ha⟩ := hj.spatial hs hr
  exact ⟨C,hC,b,((hs.and hb).and ha).mono fun _ h => ⟨h.1.1,fun x hx =>
    (h.2 _ hx).trans h.1.2.2⟩⟩

include q₀

lemma baseline (hv : Calibrated v) (l k : ℕ) :
    Envelope B.d p.H k (fun _ h _ => logField l V h) := by
  obtain ⟨C,hC,b,hb⟩ := ordinary (B := B) hv q₀.label q₀.baseline.ref l k
  refine ⟨C,hC,b,?_⟩
  filter_upwards [grid_soon q₀.built.1 hb] with i hi h ht
  exact frozen B.ok (hi h ht).1
    (mul_nonneg hC.le (Real.rpow_nonneg (grid_pos q₀.built.1 ht).le _)) (hi h ht).2

lemma correction (l k : ℕ) :
    Envelope B.d p.H k (fun i h r => logField l (W₀ i r) h) := by
  refine ⟨1,one_pos,0,?_⟩
  have hh := q₀.built.1
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l,
    hh.2.2.eventually (Iic_mem_nhds one_pos)] with i hk hl hs h ht
  rw [Real.rpow_zero,mul_one]
  exact square_mono ((q₀.past i).size _ ht _ hk _ hl)
    (pow_le_one₀ (hh.1 _).le hs)

include c₀ in
lemma full (l k : ℕ) :
    Envelope B.d p.H k (fun _ h r x => logD l (fun t => fullZ p B.d R₁ D t r x) h) := by
  obtain ⟨C,hC,hb⟩ := c₀.potential l k
  refine ⟨C,hC,-C,?_⟩
  filter_upwards [grid_soon q₀.built.1 hb] with i hi h ht
  exact along_square (P := fun e z => logD l (fun u => Z e (R₁ e D) u z) h)
    B.ok q₀.terms fun r hr => hi h ht _ (subset_wide p B.d ⟨r,hr,rfl⟩) D q₀.label


end Corner.PulseMixed
