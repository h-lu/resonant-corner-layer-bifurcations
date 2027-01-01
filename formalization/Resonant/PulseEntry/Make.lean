module
public import Resonant.PulseIter.Error
public import Resonant.PulseBatch.Logs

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

open PulseBase

/-- A label with a common layout and a correction on the whole pool of lines. -/
structure Piece (ν : Normal) (d : Data N) (D : Set (E N)) (L : Layout d) (W : Coeff N)
    (η : Line) (K : Set (E N)) (P Q : ι → Field N) (U : Family N)
    (X : Field N → Family N) : Prop where
  geom : Geometry d
  label : Label d D
  prep : Prepared ν d D L W η U
  zone : Zone L.T K
  inc : Increments d K P
  dir : Increments d K Q
  bound : Uniform d.closed 3 (path P Q X)
  vanish : Vanish (gap L.T K) (path P Q X)
  residual : ∀ a, Uniform d.closed a (PulseIter.error d U P Q X)

lemma make (hd : Geometry d) (hl : Label d D) (hu : Prepared ν d D L W η U)
    (hz : Zone L.T K) (hp : Increments d K P) (hq : Increments d K Q) :
    ∃ X, Piece ν d D L W η K P Q U X := by
  obtain ⟨χ,hχ⟩ := gate_exists two_pos (by norm_num : (2:ℝ) < 3)
  have hs := scheme hd hz hχ hu
  obtain ⟨X,hX⟩ := hs.solve hp hq
  exact ⟨X,hd,hl,hu,hz,hp,hq,hX.bound hz,hX.vanish,
    hX.residual hs hp hq hu.amp.smooth hu.error⟩

lemma line_neumann (hp : Increments d K P) (hq : Increments d K Q) (e : ι) (t : ℝ) :
    Neumann d (P e + t • Q e) := by
  intro x hx n hn
  have hc : x ∈ d.closed := frontier_subset_closure (s := d.Ω) hx
  have hh := normal_add (n := n) (hp.reg e _ hc) (hq.reg e _ hc) t
  exact hh.trans (by unfold NormalODE.df; rw [hp.neumann e _ hx _ hn,hq.neumann e _ hx _ hn]; ring)

variable (b₀ : Piece ν d D L W η K P Q U X)

include b₀ in
lemma Piece.joint : Ready d.closed (path P Q (trial U X)) :=
  (lift_ready b₀.prep.amp.smooth).add ((affine_bound b₀.inc.toFlat b₀.dir.toFlat).ready.add
    b₀.bound.ready)

include b₀ in
lemma Piece.regular : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e t,
    RegularReferenceAt (datum d P Q e t) (path P Q (trial U X) e t) h := by
  filter_upwards [b₀.joint,b₀.prep.pre.smooth] with h hr hu e t
  refine ⟨?_,fun x hx => slice (hr e t x hx)⟩
  intro x hx n hn
  change x ∈ frontier d.Ω at hx
  have hc : x ∈ d.closed := frontier_subset_closure (s := d.Ω) hx
  have hk : x ∉ K := by
    rw [b₀.geom.isOpen.frontier_eq] at hx
    exact fun hh => hx.2 (L.T.local_info x (b₀.zone.inside hh)).1
  have he : path P Q (trial U X) e t h =ᶠ[𝓝 x] U h + (P e + t • Q e) := by
    filter_upwards [b₀.zone.compact.isClosed.isOpen_compl.eventually_mem hk] with y hy
    have hv : X (P e + t • Q e) h y = 0 := b₀.vanish e t h y (Or.inl ⟨trivial,hy⟩)
    simp [path,trial,fixed,hv]
  have hs := at_x (f := affine P Q e t) (slice (b₀.inc.toFlat.affine_at b₀.dir.toFlat h e t x hc))
  change ContDiffAt ℝ ∞ (P e + t • Q e) x at hs
  rw [he.fderiv_eq,fderiv_add ((at_x (f := U) (hu.2 _ hc)).differentiableAt (by simp))
    (hs.differentiableAt (by simp)),add_apply,hu.1 x hx n hn,
    line_neumann b₀.inc b₀.dir e t x hx n hn,add_zero]


end Corner.PulseEntry
