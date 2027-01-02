module
public import Resonant.ShapeLimit.Algebra

@[expose] public noncomputable section
namespace Corner.ShapeLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside
variable {N j k i l : ℕ} {d : Data N} {v : Normal} {D : Set (E N)}
    {u w f g q p : Line} {x y e : E N} {U V : Family N} {A : Coeff N} {γ : ℝ → E N}
    {a b s t h r C : ℝ}
open ShapeTrace Asymptotics

structure Coefficients where
  H : Line
  X : Line
  Y : Line
  Z : Line

structure State where
  w : Line
  r : Line
  rr : Line
  x : Line
  xx : Line
  φφ : Line
  q : Line
  p : Line

def defect (B : Coefficients) (F : State) (h : ℝ) :=
  (F.w h)^2 - F.rr h - (F.q h)^2 - h*F.p h - h * B.H h * F.r h -
    h^2 * (B.X h * F.x h + B.Y h * F.xx h + B.Z h * F.φφ h)

def Bounded (u : Line) := ∃ c : ℝ, Tendsto u small (𝓝 c)

lemma continuous (hu : ContDiffAt ℝ ∞ u 0) : Bounded u :=
  ⟨_,hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

structure Valid (B : Coefficients) : Prop where
  H : Bounded B.H
  X : Bounded B.X
  Y : Bounded B.Y
  Z : Bounded B.Z

structure Comparison (j : ℕ) (F G : State) (a b c : ℝ) : Prop where
  value : Tendsto F.w small (𝓝 a)
  model : Tendsto G.w small (𝓝 a)
  state : Limit j (fun h => F.w h - G.w h) b
  normal : ∃ l, Limit j (fun h => F.r h - G.r h) l
  second : Limit j (fun h => F.rr h - G.rr h) c
  dx : ∃ l, Limit j (fun h => F.x h - G.x h) l
  dxx : ∃ l, Limit j (fun h => F.xx h - G.xx h) l
  dφφ : ∃ l, Limit j (fun h => F.φφ h - G.φφ h) l
  gap : Limit j (fun h => F.q h - G.q h) 0
  width : Bounded G.q
  mean : Limit j (fun h => F.p h - G.p h) 0

variable {F G : State} {B : Coefficients} {c : ℝ}

lemma suppressed (hf : Bounded f) (hg : ∃ l, Limit j g l) :
    Limit j (fun h => h*f h*g h) 0 ∧ Limit j (fun h => h^2*(f h*g h)) 0 := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  have h := down.mul hf
  rw [zero_mul] at h
  have ht := down.pow 2
  rw [zero_pow two_ne_zero] at ht
  exact ⟨hg.left_zero h,(hg.left hf).left_zero ht⟩

lemma compare (hb : Valid B) (hh : Comparison j F G a b c) :
    Limit j (fun h => defect B F h - defect B G h) (2*a*b-c) := by
  obtain ⟨_,hq⟩ := hh.width
  have hd := hh.gap.square hq (hh.gap.same hq)
  rw [mul_zero] at hd
  have hp := hh.mean.left_zero down
  have hn := (suppressed hb.H hh.normal).1
  have hx := (suppressed hb.X hh.dx).2
  have hy := (suppressed hb.Y hh.dxx).2
  have hz := (suppressed hb.Z hh.dφφ).2
  have hu := ((((((hh.state.square hh.model hh.value).sub hh.second).sub hd).sub hp).sub hn).sub
    ((hx.add hy).add hz))
  simp only [zero_add,sub_zero] at hu
  apply hu.congr
  exact Eventually.of_forall fun h => by unfold defect; ring

theorem equation (hb : Valid B) (hh : Comparison j F G a b c)
    (hf : Limit j (defect B F) 0) (hg : ContDiffAt ℝ ∞ (defect B G) 0)
    (hz : iteratedDeriv j (defect B G) 0 = 0) : c = 2*a*b := by
  have he := hf.sub (compare hb hh)
  have hm : Limit j (defect B G) (0-(2*a*b-c)) :=
    he.congr (Eventually.of_forall fun h => sub_sub_cancel ..)
  have h := hm.derivative hg
  rw [hz] at h
  have := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  linarith

end Corner.ShapeLimit
