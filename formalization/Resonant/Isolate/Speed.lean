module
public import Resonant.Isolate.Tracking
public import Resonant.Crossing.SpeedForm

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}

lemma speed_same (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (hc : Count B.d h (U h) {a} 1) (hφ : Mode B.d h (U h) a φ)
    (hψ : Mode B.d h (U h) a ψ) :
    speedForm B.d U h φ = speedForm B.d U h ψ := by
  obtain ⟨p,_,hp⟩ := hs.derivative ht
  let v := res B (classical_cont hφ.1)
  let w := res B (classical_cont hψ.1)
  have hv : ∀ x : B.d.closed, φ x = v x := fun _ => rfl
  have hw : ∀ x : B.d.closed, ψ x = w x := fun _ => rfl
  have h₁ := simple_of_mode (hs _ ht) hc hφ hv
  have h₂ := simple_of_mode (hs _ ht) hc hψ hw
  rw [speed_pair (hs _ ht) hφ hv hp,speed_pair (hs _ ht) hψ hw hp]
  rcases h₁.sign h₂.fixed h₂.unit with he|he <;> simp [he]

lemma simple_speed (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (hc : Count B.d h (U h) {level B U i h} 1)
    (hφ : Mode B.d h (U h) (level B U i h) φ) :
    SimpleSpeed B.d U h (i+1) φ (level B U i) := by
  let v := res B (classical_cont hφ.1)
  have hv : ∀ x : B.d.closed, φ x = v x := fun _ => rfl
  have he := (local_frame hs ht (i := i) (simple_of_mode (hs _ ht) hc hφ hv)).1
  obtain ⟨hl,ψ,hψ,hk⟩ := hs.speed ht (he.differentiableAt (by simp))
  rw [speed_same hs ht hc hψ hφ] at hk
  refine ⟨?_,(isOpen_Ioo.eventually_mem ht).mono fun _ h' => (hs _ h').ordered i,?_,
    (RefBuild.log_one hl).trans hk⟩
  · rw [funext (level_eq B U i)]
    exact (contDiffAt_id.pow 2).mul he
  have hh : HasDerivAt (timeH h) h 0 := by
    simpa using! (Real.hasDerivAt_exp 0).const_mul h
  have hd : HasDerivAt (level B U i) (deriv (level B U i) h) (timeH h 0) := by
    simpa [timeH] using hl.hasDerivAt
  rw [← hk,mul_comm]
  exact hd.comp 0 hh

lemma speed_at_ordered (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε)
    (ho : Ordered B.d h (U h) i a) (hc : Count B.d h (U h) {a} 1)
    (hφ : Mode B.d h (U h) a φ) :
    ∃ l, l h = a ∧ SimpleSpeed B.d U h i φ l := by
  cases i with
  | zero => obtain ⟨_,_,_,_,_,hh,_⟩ := ho; omega
  | succ i =>
    have he := ordered_unique ((hs _ ht).ordered i) ho
    subst a
    exact ⟨_,rfl,simple_speed hs ht hc hφ⟩

end Corner.Isolate
