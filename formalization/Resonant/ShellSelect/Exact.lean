module
public import Resonant.ShellUpper.Cube

@[expose] public noncomputable section
namespace Corner.ShellSelect
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A : ℝ} {χ : Line} {H : ℕ → ℝ}
open Prescription ShellUpper
variable {D : Set (E N)} {Y : Set (Field N)} {p₀ : Pulses N} {A₀ W₀ : Past N}
  {Ξ : ℕ → Controls → ScalarChart N} {γ ρ d₀ J₂ R₀ T B : ℝ} {M : ℕ} {I : ℕ → ℕ}

def Chosen (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (L ρ : ℝ) (Y : Set (Field N)) :=
  ∃ (w : Windows) (J n : ℕ → ℕ) (a : ℝ) (p : Code → Field N) (P : Code → ℕ → Chart N),
    StrictMono J ∧ w.H = H ∘ J ∧ AlphaRange v d D a ∧ Injection d Y p ∧
    (∀ z, EqOn (p z) d.p (d.closed \ d.tube D (Ioo 0 ρ))) ∧
    (∀ j, Count d (w.H j) (U (w.H j)) (Iio (-((w.H j)^L))) (n j)) ∧
    Prescribed d D w p n a P ∧
    (∀ z j, ∀ t : ℝ, |t| ≤ (w.H j)^w.power →
      Classified (d.mean (p z)) w.B w.M 0 (timeH (w.H j) t)) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, ∃ u, Corner.Upper (d.mean (p z)) h u

theorem choose (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hL : 0 < p₀.L) (hγ : 0 < γ) (hr : ρ < d.r₀)
    (hi : StrictMono I) (hH : p₀.H = H ∘ I) (he : p₀.L = L)
    (hf : PulseFamily d D U γ ρ Y p₀) (ha : AlphaRange v d D a)
    (hz : FrozenMatch v p₀ d D A₀) (hw : PulseWindows p₀ d D A₀ Ξ a d₀ J₂ γ R₀ B T M)
    (hm : Uniform d p₀ M B) (ht : OnScales d p₀ M B) :
    Chosen v d D U H L ρ Y := by
  obtain ⟨w,J,n,u,P,h⟩ := selected hv hd hl hne hu hr hf hL hγ hz ha hw
  refine ⟨w,I ∘ J,n,a,meanMap p₀ d u,P,hi.comp h.mono,by rw [h.scales,hH]; rfl,ha,
    injection hd (positive_speed hv hd hl ha) hf h.cont h.box h.diagram,
    fun z => (hf.2.2.1 _ (h.box z)).2.2.2,he ▸ h.count,h.diagram,?_,?_⟩
  · intro z j t h₁
    have h₂ : w.H j ≤ 1 := by rw [h.scales]; exact (ht (J j)).1
    have h₃ := h₁.trans (Real.rpow_le_one (h.diagram.1.1.1 _).le h₂ h.diagram.1.2.2.1.le)
    rw [h.bound,h.order,h.scales]
    exact (ht (J j)).2 t h₃ _ ⟨u z,h.box z,rfl⟩
  filter_upwards [hm] with t hx z
  obtain ⟨w,hw,_⟩ := hx _ ⟨u z,h.box z,rfl⟩
  exact ⟨w,hw⟩

end Corner.ShellSelect
