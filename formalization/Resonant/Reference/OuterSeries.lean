module
public import Resonant.Reference.PacketSolve
public import Resonant.Reference.Recursion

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

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

def drift (ρ δ : Field N) (Y : E N → Line) :=
  mixed ρ Y + coeff δ * (time (E N) * rd Y 2)

def quadratic (W : Coeff N) (j : ℕ) := ∑ i ∈ Finset.range (j+1), W i * W (j-i)
def forcing (ρ δ p : Field N) (W : Coeff N) (j : ℕ) :=
  drift ρ δ (W j) + (if j = 0 then coeff (Lap p) else slow (W (j-1))) - quadratic W j

def nextFlux (γ ρ : Field N) (Y : E N → Line) := flux γ ρ (fun x => Y x 0)

lemma Packet.drift (h : Packet K Y) (hr : Smooth K ρ) (hd : Smooth K δ) :
    Packet K (RefBuild.drift ρ δ Y) :=
  (h.mixed hr).add ((Packet.fixed hd).mul h.tsecond)

lemma Packet.forcing (hr : Smooth K ρ) (hd : Smooth K δ) (hp : Smooth K p)
    (hw : ∀ i < j+1, Packet K (W i)) : Packet K (RefBuild.forcing ρ δ p W j) := by
  refine ((Packet.drift (hw j (by omega)) hr hd).add ?_).sub ?_
  · split_ifs
    · exact Packet.fixed (lap_smooth hp)
    exact (hw (j-1) (by omega)).slow
  apply Packet.sum
  intro i hi
  exact (hw i (Finset.mem_range.mp hi)).mul (hw (j-i) (by omega))

lemma forcing_congr {W' : Coeff N} (he : ∀ i < j+1, W i = W' i) :
    forcing ρ δ p W j = forcing ρ δ p W' j := by
  have hq : quadratic W j = quadratic W' j := Finset.sum_congr rfl fun i hi =>
    congrArg₂ (· * ·) (he _ (Finset.mem_range.mp hi)) (he (j-i) (by omega))
  rw [forcing,forcing,hq,he j (by omega),he (j-1) (by omega)]

/-- The slow field p here is the whole outer leading profile. -/
structure Outer (K : Set (E N)) (γ ρ δ p q : Field N) (W : Coeff N) : Prop where
  packet : ∀ i, Packet K (W i)
  first : W 0 = wave q (pulse 1 0)
  step : ∀ i, Germ K (principal γ (W (i+1))) (forcing ρ δ p W i)
  neumann : ∀ i, ∀ x ∈ K, deriv (W (i+1) x) 0 = nextFlux γ ρ (W i) x

lemma outer_series (hg : Positive K γ) (hr : Smooth K ρ) (hd : Smooth K δ)
    (hp : Smooth K p) (hq : Smooth K q) : ∃ W, Outer K γ ρ δ p q W := by
  let Q : ℕ → Coeff N → (E N → Line) → Prop
    | 0,_,Y => Y = wave q (pulse 1 0)
    | i+1,W,Y => Germ K (principal γ Y) (forcing ρ δ p W i) ∧
        ∀ x ∈ K, deriv (Y x) 0 = nextFlux γ ρ (W i) x
  have hc : ∀ j f g, (∀ i < j, f i = g i) → Q j f = Q j g := by
    rintro (_|j) f g he
    · rfl
    dsimp [Q]
    rw [forcing_congr (ρ := ρ) (δ := δ) (p := p) he,he j (by omega)]
  have hs (j : ℕ) (W : Coeff N) (hw : ∀ i < j, Packet K (W i)) :
      ∃ Y, Packet K Y ∧ Q j W Y := by
    cases j with
    | zero => exact ⟨_,Packet.wave hq (Modes.wave 1 le_rfl 0),rfl⟩
    | succ j =>
      exact (Packet.forcing hr hd hp hw).solve hg
        (flux_reg hg hr ((hw j (by omega)).at_line 0))
  obtain ⟨W,hw,he⟩ := recursion (fun _ => Packet K) Q hc hs
  exact ⟨W,hw,he 0,fun i => (he (i+1)).1,fun i => (he (i+1)).2⟩

lemma Outer.kernel (hw : Outer K γ ρ δ p q W) :
    principal γ (W 0) = 0 := by
  rw [hw.first]
  have h : liftH (wave q (pulse 1 0)) = 0 := by
    funext x
    change helm (q x • pulse 1 0) = 0
    rw [helm_scale _ (Modes.wave _ le_rfl _),helm_kernel,smul_zero]
  rw [principal,h,mul_zero]

end Corner.RefBuild
