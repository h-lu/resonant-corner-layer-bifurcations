module
public import Resonant.PulsePrep.Leading

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}

def Off (K : Set (E N)) (F : E N → Line) := ∀ x, x ∉ K → F x = 0

structure Rapid (O K : Set (E N)) (F : E N → Line) : Prop where
  decay : Schwartz O F
  off : Off K F

lemma Off.plus (hf : Off K F) (hg : Off K G) : Off K (F+G) := by
  intro x hx
  rw [Pi.add_apply,hf _ hx,hg _ hx,add_zero]

lemma Off.minus (hf : Off K F) (hg : Off K G) : Off K (F-G) := by
  intro x hx
  rw [Pi.sub_apply,hf _ hx,hg _ hx,sub_zero]

lemma Off.mul (hf : Off K F) (G : E N → Line) : Off K (G*F) := by
  intro x hx
  rw [Pi.mul_apply,hf _ hx,mul_zero]

lemma Off.rd (hf : Off K F) (k : ℕ) : Off K (NormalODE.rd F k) := by
  intro x hx
  rw [NormalODE.rd,hf _ hx]
  ext s
  simp

lemma Off.pd (hf : Off K F) (hk : IsClosed K) (e : E N) : Off K (NormalODE.pd F e) := by
  intro x hx
  ext s
  have he : (fun y => F y s) =ᶠ[𝓝 x] (0 : Field N) :=
    (hk.isOpen_compl.eventually_mem hx).mono fun y hy => congrFun (hf y hy) s
  rw [NormalODE.pd,he.fderiv_eq]
  simp

lemma Off.sum {ι : Type} {s : Finset ι} {f : ι → E N → Line}
    (hf : ∀ i ∈ s, Off K (f i)) : Off K (∑ i ∈ s, f i) := by
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => hf i hi _ hx)

namespace Rapid

lemma zero (O K : Set (E N)) : Rapid O K 0 :=
  ⟨fun _ _ _ => NormalODE.Symbol.zero _ _ _, fun _ _ => rfl⟩

lemma reg (hf : Rapid O K F) : Reg O F := (hf.decay 0).reg

lemma add (hf : Rapid O K F) (hg : Rapid O K G) (ho : IsOpen O) : Rapid O K (F+G) :=
  ⟨fun m => (hf.decay m).plus (hg.decay m) ho,hf.off.plus hg.off⟩

lemma sub (hf : Rapid O K F) (hg : Rapid O K G) (ho : IsOpen O) : Rapid O K (F-G) :=
  ⟨fun m => (hf.decay m).minus (hg.decay m) ho,hf.off.minus hg.off⟩

lemma mul (hf : Rapid O K F) (hg : Both O m G) (ho : IsOpen O) : Rapid O K (G*F) := by
  refine ⟨fun n => ?_,hf.off.mul G⟩
  simpa using hg.mul (hf.decay (n-m)) ho

lemma line (hf : Rapid O K F) (k : ℕ) : Rapid O K (rd F k) := by
  refine ⟨fun n => ?_,hf.off.rd k⟩
  simpa using (hf.decay (n+k)).line k

lemma slow (hf : Rapid O K F) (ho : IsOpen O) (hk : IsClosed K) :
    Rapid O K (RefBuild.slow F) :=
  ⟨fun m => slow_bound ho (hf.decay m),Off.sum fun _ _ => (hf.off.pd hk _).pd hk _⟩

lemma mixed (hf : Rapid O K F) (ho : IsOpen O) (hk : IsClosed K) (hg : Smooth O g) :
    Rapid O K (RefBuild.mixed g F) := by
  refine ⟨fun m => ?_,Off.sum fun _ _ =>
    ((hf.off.rd 1).mul _).plus (((hf.off.rd 1).pd hk _).mul _)⟩
  simpa using mixed_bound ho hg (hf.decay (m+1))

lemma sum {ι : Type} {s : Finset ι} {f : ι → E N → Line}
    (ho : IsOpen O) (hf : ∀ i ∈ s, Rapid O K (f i)) : Rapid O K (∑ i ∈ s, f i) :=
  ⟨fun m => both_sum ho (fun i hi => (hf i hi).decay m),Off.sum fun i hi => (hf i hi).off⟩

end Rapid


end Corner.Slow
