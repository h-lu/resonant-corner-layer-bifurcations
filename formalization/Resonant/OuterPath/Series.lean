module
public import Resonant.OuterPath.Source

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


structure Built (M : Setup N) (L : Sequence N) : Prop where
  waves : ∀ i, Waves M (L i)
  first : L 0 = waveOf (edge M) (pulse 1 0)
  step : ∀ i, EqualNear M (Waves.leading (L (i+1))) (rhs M L i)
  flux : ∀ i (c : Sample.Path N), c.base.d ∈ M.P.S → ∀ t x, x ∈ off c.base.d →
    deriv (L (i+1) (c.run t) x) 0 = slope M (L i) (c.run t) x

lemma series (M : Setup N) : ∃ L, Built M L := by
  let Q : ℕ → Sequence N → Profile N → Prop
    | 0,_,Y => Y = waveOf (edge M) (pulse 1 0)
    | i+1,L,Y => EqualNear M (Waves.leading Y) (rhs M L i) ∧ ∀ c : Sample.Path N,
        c.base.d ∈ M.P.S → ∀ t x, x ∈ off c.base.d →
          deriv (Y (c.run t) x) 0 = slope M (L i) (c.run t) x
  have hd : ∀ j L L', (∀ i < j, L i = L' i) → Q j L = Q j L' := by
    rintro (_|j) L L' he
    · rfl
    dsimp [Q]
    rw [rhs_congr M he,he j (by omega)]
  have hp (j : ℕ) (L : Sequence N) (h : ∀ i < j, Waves M (L i)) :
      ∃ Y, Waves M Y ∧ Q j L Y := by
    cases j with
    | zero => exact ⟨_,Waves.wave (edge_stable M) (Modes.wave _ le_rfl 0),rfl⟩
    | succ j => exact (source h).solve (h _ (by omega)).flux
  obtain ⟨L,hw,hQ⟩ := recursion (fun _ => Waves M) Q hd hp
  exact ⟨L,hw,hQ 0,fun i => (hQ (i+1)).1,fun i => (hQ (i+1)).2⟩

def approx (M : Setup N) (L : Sequence N) (j : ℕ) (a : Site N) :=
  outside (base a) (mass a) (distance M a) (fiber L a) j

namespace Built
variable {L : Sequence N}

lemma outer (h : Built M L) (hc : c.base.d ∈ M.P.S) (t : ℝ) :
    Outer (off c.base.d) (mass (c.run t)) (distance M (c.run t))
      (err M (c.run t)) (base (c.run t)) (edge M (c.run t)) (fiber L (c.run t)) :=
  ⟨fun i => (h.waves i).packet hc t,congrFun h.first _,fun i => (h.step i).space hc t,
    fun i => h.flux i c hc t⟩

lemma normal (h : Built M L) (hc : c.base.d ∈ M.P.S) (t : ℝ) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    Neumann (c.run t).d (approx M L j (c.run t) r) := by
  have hd := (c.run t).valid
  have hf : Fits M.cut (c.run t).d := (M.fits _ hc).mean _
  have hp := hf.phase_ok hd
  intro x hx n hn
  exact (h.outer hc t).normal (smooth_m hd) hp.scale hp.mass (wall_off c.base.valid hx)
    (phase_wall hd M.cut.gate M.pos hx) (hf.wall.phase_gradient hd M.cut.gate M.pos hx hn)
    (normal_length hd hx hn) (amplitude_at hd M.cut.wallCut hx _) j hr

end Built


end Corner.OuterPath
