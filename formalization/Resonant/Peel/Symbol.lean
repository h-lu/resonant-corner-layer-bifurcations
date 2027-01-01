module
public import Resonant.Harmonics.Decay
public import Resonant.FormSpeed.Raw

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope


def flip (F : Strip.Field) := fun x z => F (z,x)

def Symbol (F : Strip.Field) := ∃ l, Symbolic l (flip F)

namespace Symbol

lemma add (hf : Symbol F) (hg : Symbol G) : Symbol (F+G) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨max a b,((ha.1.mono (le_max_left _ _)).plus (hb.1.mono (le_max_right _ _))
    isOpen_univ),ha.2.add hb.2⟩

lemma mul (hf : Symbol F) (hg : Symbol G) : Symbol (F*G) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,ha.1.mul hb.1 isOpen_univ,ha.2.mul hb.2⟩

lemma space : Symbol Prod.fst := ⟨1,time_symbol⟩

lemma core (ha : Envelope.Smooth a) : Symbol (fun p => a p.2) := by
  have he : Symbolic 0 (fun _ _ => 1) := by
    have hh : Envelope.normal (row id) = fun _ _ => 1 := by funext x z; exact deriv_id z
    rw [← hh]
    exact Envelope.time_symbol.deriv
  refine ⟨0,?_⟩
  unfold flip
  simpa only [mul_one] using he.scale ha

lemma const (a : ℝ) : Symbol (fun _ => a) :=
  core (a := fun _ => a) ⟨contDiff_const,fun _ => rfl⟩

lemma poly (hf : Symbol F) : Shear.Poly (fun q => F q.p) := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨n,C,hC,h⟩ := Falloff.polynomial hl
  exact ⟨n,IsBigO.of_bound C (Eventually.of_forall fun q => by
    rw [norm_weight]; exact h _ _)⟩

lemma action {B : ℝ → Wave} (hf : Symbol F) (hb : Harmonics.Amplitude B) :
    Harmonics.Amplitude (fun k => B k * toWave (flip F)) := by
  obtain ⟨_,ha⟩ := hf
  exact hb.mul ha

end Symbol


end Corner.Peel
