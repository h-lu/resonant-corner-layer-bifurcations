module
public import Resonant.RootMotion.Adjacent
public import Corner.Endpoint

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

def state (U : Family N) (χ : ClusterChart N k) (H : ℝ) (z : ℝ × E k) :=
  lift U (timeH H z.1) (χ.w z.1 z.2)

structure Patch (d : Data N) (U : Family N) (χ : ClusterChart N k) (H A : ℝ) (M : ℕ)
    (θ r : ℝ) (o : ℕ) (t : ℝ) : Prop where
  slice : Slice χ.G r t
  layer : ∀ x ∈ zeros χ.G r t, Layer d d.surface A M θ (timeH H t) (state U χ H (t,x))
  unique : ∀ x ∈ zeros χ.G r t, ∀ y ∈ zeros χ.G r t,
    Same d (state U χ H (t,x)) (state U χ H (t,y)) → x = y
  inertia : ∀ x ∈ zeros χ.G r t, LiftInertia d (timeH H t) (state U χ H (t,x))
    (fderiv ℝ (χ.G t) x) o
  regularity : ∀ x ∈ zeros χ.G r t, ∀ y ∈ d.closed, ContDiffAt ℝ ∞
    (fun p : (ℝ × E k) × E N => χ.w p.1.1 p.1.2 p.2) ((t,x),y)

lemma smooth_w (h : ClusterSlice d U f (density N) H (timeH H t) t T C₀ (Icc (-(H^9)) (H^9)) χ)
    (hx : ‖x‖ ≤ H^T) {z : E N} (hz : z ∈ d.closed) : ContDiffAt ℝ ∞
    (fun p : (ℝ × E k) × E N => χ.w p.1.1 p.1.2 p.2) ((t,x),z) := by
  obtain ⟨_,_,he⟩ := h.2.2.2
  have hw := ((he _ hx).1.2.2.2.2.2.2.2 z hz).1
  apply ContDiffAt.add _ hw
  change ContDiffAt ℝ ∞ (fun p : (ℝ × E k) × E N => ∑ i, p.1.2 i * χ.frame p.1.1 i p.2) ((t,x),z)
  refine ContDiffAt.sum (fun i _ => ?_)
  have hv := (h.2.1 i z hz).comp
    (f := fun p : (ℝ × E k) × E N => (p.1.1,p.2)) ((t,x),z)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ((EuclideanSpace.proj i).contDiff.contDiffAt.comp _ contDiffAt_fst.snd).mul hv

lemma patches (hw : EndWindow d U f tor k A M θ H p T C₀ B C) :
    ∃ χ : ClusterChart N k, ∃ o, ∀ t : ℝ, |t| ≤ H^p →
      Patch d U χ H A M θ (H^T) o t ∧
      (H^p/2 ≤ |t| → AtEnd d U f χ tor o (timeH H t) t (H^T) B C) := by
  obtain ⟨χ,o,hχ⟩ := hw
  refine ⟨χ,o,fun t ht => ?_⟩
  obtain ⟨hs,hc,hu,hl,he⟩ := hχ t ht
  obtain ⟨q,hq,hg⟩ := hs.2.2.2
  have heq : q = o := hq.unique hc
  subst q
  have hh (x : E k) (hx : x ∈ zeros χ.G (H^T) t) := ((hg x hx.1).2 hx.2).2
  refine ⟨⟨⟨fun x hx => (hg x hx).1.2.2.2.2.2.1,fun x hx => (hl x hx).1,?_⟩,
    fun x hx => (hl x hx).2.1,?_,hh,fun _ hx _ hz => smooth_w hs hx.1 hz⟩,he⟩
  · intro x hx
    obtain ⟨n,z,hi,_⟩ := hh x hx
    exact ⟨n,z,hi⟩
  intro x hx y hy h
  exact (hu _ (hl x hx).2.1).unique ⟨hx,fun _ _ => rfl⟩ ⟨hy,h⟩

variable (h : Patch d U χ H A M θ r o t)
include h

lemma Patch.smooth (hx : x ∈ zeros χ.G r t)
    (hU : ∀ z ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (timeH H t,z))
    {z : E N} (hz : z ∈ d.closed) :
    ContDiffAt ℝ ∞ (Function.uncurry (state U χ H)) ((t,x),z) := by
  have hh : ContDiffAt ℝ ∞ (fun p : (ℝ × E k) × E N => timeH H p.1.1) ((t,x),z) := by
    unfold timeH
    fun_prop
  have hu := (hU z hz).comp
    (f := fun p : (ℝ × E k) × E N => (timeH H p.1.1,p.2)) ((t,x),z) (hh.prodMk contDiffAt_snd)
  exact hu.add (hh.mul (h.regularity x hx z hz))

lemma Patch.singular (hx : x ∈ zeros χ.G r t) (he : ¬simple χ.G t x) :
    Singular d (timeH H t) (state U χ H (t,x)) := by
  obtain ⟨n,z,hi,⟨_,hz⟩,_⟩ := h.inertia _ hx
  have hn : z ≠ 0 := by rintro rfl; exact he ⟨n,hi⟩
  obtain ⟨vals,e,hv,_⟩ := hz.1
  let i : Fin z := ⟨0,Nat.pos_of_ne_zero hn⟩
  have heq : vals i = 0 := (hv i).1
  exact ⟨(h.layer x hx).2.1.1,e i,heq ▸ (hv i).2⟩

lemma Patch.marks (hx : x ∈ zeros χ.G r t)
    (hi : Inertia d (timeH H t) (state U χ H (t,x)) (o + n) j) :
    FiniteInertia (fderiv ℝ (χ.G t) x) n j := by
  obtain ⟨m,l,hf,hh,_⟩ := h.inertia _ hx
  rwa [Nat.add_left_cancel (hi.1.unique hh.1),hi.2.unique hh.2]

end Corner.SingularPatch
