module
public import Resonant.FiniteMean.Freeze
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

/-- The error, regularity and past dependence of the adjusted approximations
on one common sequence. No spectral response estimates enter the proof. -/
theorem freeze_errors (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hU : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) :
    ∃ p : Pulses N, ∃ I : ℕ → ℕ, StrictMono I ∧ p.H = H ∘ I ∧ p.L = L ∧
      PulseFamily d D U γ ρ Y p ∧ (∃ d₀ J₂, PulseTests v p.χ₁ p.χ₂ d₀ J₂) ∧
      CompactData d (dataSet p d) ∧ BoundedDirections d (directions p d) ∧
      (∀ u w, Box u → Box w → ∀ t,
        p.dataAt d (move u w t) = vary (p.dataAt d u) ((p.dataAt d w).p - d.p) t) ∧
      ∃ A₀ : Past N, FrozenError p d A₀ ∧
        (∀ i u, Box u → Reference v (p.earlier d u i) D (A₀ i u) ∧
          (∀ w, Box w → (∀ j < i, u j = w j) → A₀ i u = A₀ i w)) ∧
        ∀ i, ∀ h ∈ Icc (p.H i/2) (2*p.H i), ∀ u, Box u →
          RegularReferenceAt (p.earlier d u i) (A₀ i u) h ∧
          RegularReferenceAt (p.dataAt d u) (adjusted p d A₀ i u) h := by
  obtain ⟨_,_,hs⟩ := starting hm
  obtain ⟨χ₁,χ₂,d₀,J₂,ht⟩ := Pulse.tests hv
  obtain ⟨V,hV⟩ := baseline hv hd hl
  obtain ⟨A,hA⟩ := select hv hd hl hU hs hy hr ht hV
  obtain ⟨J,hJ⟩ := hA.exists
  obtain ⟨I,hi,⟨hh,hf,n,ε,hb⟩,A₀,W,hf',_⟩ := hJ (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial)
  refine ⟨_,I,hi,rfl,rfl,hf,⟨d₀,J₂,ht⟩,compact_data hd hf,hb.terms.bounded d,
    fun _ _ hu hw => hb.terms.line d hu hw,A₀,hf'.frozen hd hh hb,?_,?_⟩
  · exact fun i u _ => ⟨(hf'.earlier i u).1,fun w _ => (hf'.earlier i u).2 w⟩
  exact fun i _ ht _ hu => hf'.regular hd hl hr.2 hf hb.terms i ht hu


end Corner.FiniteMean
