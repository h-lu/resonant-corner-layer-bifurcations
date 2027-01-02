module
public import Resonant.PulseEntry.Inner

@[expose] public noncomputable section
namespace Corner.PulseEntry
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace

def outerDisplacement (d : Data N) (U : Family N) (x : E N) (h : ℝ) := U h x - d.m x

def wallDisplacement (d : Data N) (U : Family N) (χ : Line) (z n : E N) (s h : ℝ) :=
  outerDisplacement d U (z - s • n) h - boundaryTerm d χ h z n s

lemma Piece.outer_eq (b₀ : Piece ν d D L W η K P Q U X) (hk : K ⊆ d.strip)
    (hx : x ∉ d.strip) (e : ι) (t : ℝ) :
    outerDisplacement (datum d P Q e t) (path P Q (trial U X) e t) x =
      outerDisplacement d U x := by
  funext h
  have he : X (P e + t • Q e) h x = 0 := b₀.vanish e t h x
    (Or.inl ⟨trivial,fun ht => hx (hk ht)⟩)
  simp only [outerDisplacement,path,trial,datum,Data.mean,Data.m,Pi.add_apply,fixed,he]
  ring

lemma Piece.flux (b₀ : Piece ν d D L W η K P Q U X)
    (hx : x ∈ frontier d.Ω) (hy : Outward d.Ω x y) (e : ι) (t : ℝ) :
    fderiv ℝ (datum d P Q e t).m x y = fderiv ℝ d.m x y := by
  have hc : x ∈ d.closed := frontier_subset_closure (s := d.Ω) hx
  have hr : ContDiffAt ℝ ∞ (P e + t • Q e) x :=
    (b₀.inc.reg e _ hc).add (contDiffAt_const.smul (b₀.dir.reg e _ hc))
  have he : (datum d P Q e t).m = d.m + (P e + t • Q e) := by
    ext
    simp only [Data.m,datum,Data.mean,Pi.add_apply]
    ring
  rw [he,fderiv_add ((smooth_m b₀.geom x (wall_off b₀.geom hx)).differentiableAt (by simp))
    (hr.differentiableAt (by simp)),add_apply,line_neumann b₀.inc b₀.dir e t x hx y hy,add_zero]

lemma Piece.wall_eq (b₀ : Piece ν d D L W η K P Q U X) (hk : K ⊆ d.strip)
    (hx : x ∈ frontier d.Ω) (hy : Outward d.Ω x y) (hs : s ∈ Ico 0 L.b) (e : ι) (t : ℝ) :
    wallDisplacement (datum d P Q e t) (path P Q (trial U X) e t) L.χb x y s =
      wallDisplacement d U L.χb x y s := by
  have he := (b₀.prep.composite.2.2.1.2 x hx y hy s hs).2.1
  funext h
  rw [wallDisplacement,wallDisplacement,b₀.outer_eq hk he]
  simp only [boundaryTerm,b₀.flux hx hy e t]
  rfl

lemma Piece.wall_bound (b₀ : Piece ν d D L W η K P Q U X) (hk : K ⊆ d.strip) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ frontier d.Ω, ∀ y,
      Outward d.Ω x y → ∀ s ∈ Ico 0 L.b,
        LineValue (fun t => logD i (wallDisplacement (datum d P Q e t)
          (path P Q (trial U X) e t) L.χb x y s) h) (C*h^3/(h+|d.q (x-s • y)|)) := by
  obtain ⟨C,hC,hb⟩ := b₀.prep.composite.2.2.2.2.1 i
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh e x hx y hy s hs
  simp only [b₀.wall_eq hk hx hy hs]
  exact LineValue.const (hh _ hx _ hy _ hs)

lemma Piece.outer_bound (b₀ : Piece ν d D L W η K P Q U X) (hk : K ⊆ d.strip) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ d.closed \ d.strip,
      L.b ≤ infDist x (frontier d.Ω) →
        LineValue (fun t => logD i (outerDisplacement (datum d P Q e t)
          (path P Q (trial U X) e t) x) h) (C*h^3/(h+|d.q x|)) := by
  obtain ⟨C,hC,hb⟩ := b₀.prep.composite.2.2.2.2.2 i
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh e x hx hy
  simp only [b₀.outer_eq hk hx.2]
  exact LineValue.const (hh x hx hy)


end Corner.PulseEntry
