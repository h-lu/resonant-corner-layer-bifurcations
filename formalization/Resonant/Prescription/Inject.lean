module
public import Resonant.Prescription.Recover

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

variable {γ d₀ J₂ p₀ : ℝ} {A₀ : Past N} {w₀ : Windows}
  {I J : ℕ → ℕ} {Y : Set (Field N)} {X : ℕ → Controls → ScalarChart N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {e : ℕ → ℝ} {P₀ : Code → ℕ → Chart N}
  {g₀ : Code → Field N} {u : Code → Controls}

lemma schedule_code (hw : w₀.valid) (z : Code) (i : ℕ) :
    Schedule ((w₀.H i)^w₀.power) (center z i) (kind z i) (w₀.δ i) :=
  ⟨abs_le.mpr (z i).1.2,abs_le.mpr (z i).2.2,
    (hw.2.2.2.2.2.1 i).1,(hw.2.2.2.2.2.1 i).2⟩

theorem determined (hd : Geometry d) (ha : 0 < a)
    (hp : Prescribed d D w₀ g₀ I a P₀) {z z' : Code}
    (hg : Same d (g₀ z) (g₀ z')) : z = z' := by
  obtain ⟨hw,_,_,_,hh⟩ := hp
  funext i
  obtain ⟨h,h'⟩ := recover hd hg (hh z i) (hh z' i)
    (schedule_code hw z i) (schedule_code hw z' i) ha
  exact Prod.ext (Subtype.ext h) (Subtype.ext h')

lemma shifted_jets {g₁ g₂ : Field N} (hd : Geometry d)
    (h₁ : Smooth d.closed g₁) (h₂ : Smooth d.closed g₂) (hg : JetEq d.surface g₁ g₂) :
    JetEq d.surface (g₁+d.q) (g₂+d.q) ∧ JetEq d.surface (g₁-d.q) (g₂-d.q) := by
  have hq := hd.2.2.2.1
  constructor <;> intro y hy j
  · rw [iteratedFDeriv_add_apply ((h₁ y hy.1).of_le (by simp)) ((hq y hy.1).of_le (by simp)),
      iteratedFDeriv_add_apply ((h₂ y hy.1).of_le (by simp)) ((hq y hy.1).of_le (by simp)),
      hg _ hy j]
  rw [iteratedFDeriv_sub_apply ((h₁ y hy.1).of_le (by simp)) ((hq y hy.1).of_le (by simp)),
    iteratedFDeriv_sub_apply ((h₂ y hy.1).of_le (by simp)) ((hq y hy.1).of_le (by simp)),
    hg _ hy j]

def meanMap (p : Pulses N) (d : Data N) (u : Code → Controls) (z : Code) :=
  (p.dataAt d (u z)).p

theorem injection (hd : Geometry d) (ha : 0 < a) (hf : PulseFamily d D U γ r Y p)
    (hu : Continuous u) (hb : ∀ z, Box (u z))
    (hp : Prescribed d D w₀ (meanMap p d u) I a P₀) :
    Injection d Y (meanMap p d u) := by
  have he (z) := hf.2.2.1 _ (hb z)
  refine ⟨fun z => ⟨(he z).1,(he z).2.1⟩,fun _ _ => determined hd ha hp,?_,?_⟩
  · intro z l ε hε
    exact (hu.continuousAt.eventually (hf.2.2.2.2 _ (hb z) l ε hε)).mono
      fun _ hi => hi (hb _)
  intro z z'
  have h : JetEq d.surface (meanMap p d u z) (meanMap p d u z') :=
    fun y hy j => ((he z).2.2.1 y hy j).trans ((he z').2.2.1 y hy j).symm
  exact ⟨h,shifted_jets hd (he z).1 (he z').1 h⟩

end Corner.Prescription
