module
public import Resonant.Target.Continuous

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

def index (n i : ℕ) := n+i

lemma mono (n : ℕ) : StrictMono (index n) := fun _ _ h => Nat.add_lt_add_left h n

lemma tends (n : ℕ) : Tendsto (index n) atTop atTop := (mono n).tendsto_atTop

lemma down (hh : Down H) (n : ℕ) : Down (H ∘ index n) :=
  ⟨fun _ => hh.1 _,hh.2.1.comp_monotone (mono n).monotone,hh.2.2.comp (tends n)⟩

lemma flat {f : ℕ → ℝ} (hf : SeqFlat H f) (n : ℕ) : SeqFlat (H ∘ index n) (f ∘ index n) := by
  intro K hK
  obtain ⟨C,hC,he⟩ := hf K hK
  exact ⟨C,hC,(tends n).eventually he⟩

def pad (n : ℕ) (r : Controls) : Controls := fun j => if j < n then 0 else r (j-n)

lemma box (hr : Box r) (n : ℕ) : Box (pad n r) := by
  intro j
  by_cases h : j < n
  · simp [pad,h]
  simpa only [pad,ite_eq_right h] using hr (j-n)

@[simp] lemma pad_index (n : ℕ) (r : Controls) (i : ℕ) :
    pad n r (index n i) = r i := by simp [pad,index]

lemma pad_move (n : ℕ) (r u : Controls) (t : ℝ) :
    pad n (move r u t) = move (pad n r) (pad n u) t := by
  funext j
  by_cases h : j < n <;> simp [pad,move,h]

lemma pad_cont (n : ℕ) : Continuous (pad n) := by
  apply continuous_pi
  intro j
  by_cases h : j < n
  · simp [pad,h,continuous_const]
  simpa only [pad,ite_eq_right h] using continuous_apply (A := fun _ : ℕ => ℝ × ℝ) (j-n)

def extend (n : ℕ) (z : Code) : Code := fun j => z (j-n)

lemma extend_cont (n : ℕ) : Continuous (extend n) :=
  continuous_pi fun _ => continuous_apply _

@[simp] lemma extend_index (n : ℕ) (z : Code) (i : ℕ) :
    extend n z (index n i) = z i := by simp [extend,index]

def cut (p : Pulses N) (n : ℕ) : Pulses N :=
  ⟨p.H ∘ index n,p.J+n,p.L,p.χ₁,p.χ₂,p.Ψ ∘ index n,p.e ∘ index n,p.f ∘ index n⟩

def lift {X : Type} (f : ℕ → Controls → X) (n i : ℕ) (r : Controls) :=
  f (index n i) (pad n r)

@[simp] lemma H_eq (p : Pulses N) (n i : ℕ) : (cut p n).H i = p.H (index n i) := rfl

@[simp] lemma S_eq (p : Pulses N) (n i : ℕ) : (cut p n).S i = p.S (index n i) := by
  simp [Pulses.S,Pulses.D₀,cut,index,Nat.add_assoc]

@[simp] lemma nu_eq (p : Pulses N) (n i : ℕ) : (cut p n).nu i = p.nu (index n i) := by
  rw [Pulses.nu,S_eq]; rfl

@[simp] lemma order (p : Pulses N) (n i : ℕ) : (cut p n).J+i = p.J+index n i :=
  Nat.add_assoc ..


end Corner.Tail
