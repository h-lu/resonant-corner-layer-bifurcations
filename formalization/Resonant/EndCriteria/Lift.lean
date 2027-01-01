module
public import Resonant.LayerMatch.Class

@[expose] public noncomputable section
namespace Corner.EndCriteria
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}

def roots (F : E k → E k) (r : ℝ) := {x | ‖x‖ ≤ r ∧ F x = 0}

def Reduced (E₀ : E k → ℝ) (F : E k → E k) (tor : Bool) (t r a b : ℝ) :=
  ∃ x ∈ roots F r,
    FiniteInertia (fderiv ℝ F x) (if t < 0 then k else 0) 0 ∧
    ∃ f : PhaseEnergy, OnPhases f ∧ ∃ w : Angles → E k,
      PhaseReduction E₀ F tor t r a b x f w ∧
      BijOn w {z | Critical tor t a b f z} (roots F r \ {x}) ∧
      ∀ z, Critical tor t a b f z → ∃ n l,
        FiniteInertia (fderiv ℝ (gradient (f z.1)) z.2) n l ∧
        FiniteInertia (fderiv ℝ F (w z)) (correction tor a b z.1 + n) l

def energy (B : Base N) (U : Family N) (β : Weight B) (H t : ℝ)
    (C : ClusterChart N k) :=
  fun x => graphEnergy B.d U β.field (density N) (timeH H t) (C.w t x)

lemma unique (h : FiniteInertia J₀ m n) (h' : FiniteInertia J₀ j l') : m = j ∧ n = l' := by
  obtain ⟨hs,hk,hm,hn⟩ := h
  obtain ⟨_,_,hj,hl⟩ := h'
  exact ⟨hm.symm.trans hj,hn.symm.trans hl⟩

lemma physical (hi : LiftInertia B.d h f J₀ o) (he : FiniteInertia J₀ m n) :
    Inertia B.d h f (o + m) n := by
  obtain ⟨j,l,hj,hp,_⟩ := hi
  obtain ⟨rfl,rfl⟩ := unique he hj
  exact hp

lemma regular (hi : Inertia B.d h f o 0) : Regular B.d h f := by
  rintro ⟨u,hu⟩
  have h₁ : (1:ℕ) ≤ 0 := hi.2.2 ⟨fun _ => 0,fun _ => u,fun _ => ⟨rfl,hu⟩,
    fun i j he => (he (Subsingleton.elim i j)).elim⟩
  omega

theorem atEnd (D : Included B U β A' M' θ H P T' J' C o) (ht : |t| ≤ H ^ P)
    (he : Reduced (energy B U β H t C) (C.G t) tor t (H^T') a b) :
    AtEnd B.d U β.field C tor o (timeH H t) t (H^T') a b := by
  obtain ⟨x,hx,hi,f,hf,w,hp,hb,hh⟩ := he
  have hn := physical (solves D ht hx).2 hi
  refine ⟨x,hx,regular hn,hn,f,hf,w,hp,hb,?_⟩
  intro z hz
  obtain ⟨n,l,hn,hl⟩ := hh z hz
  have hw := (hb.1 hz).1
  refine ⟨n,l,hn,hl,?_⟩
  rw [Nat.add_assoc]
  exact physical (solves D ht hw).2 hl

end Corner.EndCriteria
