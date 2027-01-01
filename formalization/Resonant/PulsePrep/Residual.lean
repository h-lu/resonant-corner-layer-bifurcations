module
public import Resonant.PulsePrep.Transfer

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}

def err (p : Pulses N) (d : Data N) (A₀ : Past N) (i l : ℕ) (h : ℝ) :=
  (fun r x => logD l (fun t => residual (p.earlier d r i) (A₀ i r) t x) h) -
    (fun r => h • Lap (tail p r (i+1)))

lemma Stage.terms (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W) : Terms p := by
  obtain ⟨_,_,hb⟩ := q.built.2.2
  exact hb.terms

lemma minus_lap (ht : Terms p) (hd : Geometry d)
    (hb : SquareJet d (fun r => h • Lap (tail p r i)) k b) :
    SquareJet d (-(fun r => h • Lap (tail p r i))) k b := by
  apply square_of_affine hd
  · exact fun r hr x hx => ((hb r hr).1 x hx).neg
  · intro r hr x hx
    simpa only [Pi.neg_apply,iteratedFDeriv_neg_apply,norm_neg] using (hb r hr).2.1 x hx
  intro r w hr hw t
  simp only [Pi.neg_apply,ht.tail_move hr hw,
    lap_affine (ht.tail_reg hr i) (ht.tail_reg hw i),smul_add,smul_comm h t,
    neg_add,smul_neg]

theorem Stage.err_jet (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
    (hd : Geometry d) (k l : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ h ∈ Icc (p.H i/2) (2*p.H i),
      SquareJet d (err p d A₀ i l h) k (C*(p.H i)^(3*(p.J+i))) := by
  obtain ⟨_,_,hb⟩ := q.built.2.2
  obtain ⟨C,hC,hc⟩ := (q.past.frozen hd q.built.1 hb).2 k l
  refine ⟨C+C,by positivity,?_⟩
  filter_upwards [hc] with i hi h hh
  obtain ⟨he,ht⟩ := hi h hh
  rw [delta_eq] at ht
  rw [err,sub_eq_add_neg,add_mul]
  exact square_add hd he (minus_lap q.terms hd ht)

lemma tail_step (p : Pulses N) (r : Controls) (i : ℕ) :
    tail p r i = tail p r (i+1) + p.term r i := by
  rw [tail,tail,prior,prior,Finset.sum_range_succ]
  abel

lemma lap_term (he : ContDiffAt ℝ ∞ (p.e i) x) (hf : ContDiffAt ℝ ∞ (p.f i) x)
    (r : Controls) :
    Lap (p.term r i) x =
      p.H i * (p.S i*(r i).1*Lap (p.e i) x + p.nu i*(r i).2*Lap (p.f i) x) := by
  have h₁ : ContDiffAt ℝ 2 (p.e i) x := he.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 (p.f i) x := hf.of_le (by simp)
  have h₃ : ContDiffAt ℝ 2 ((p.S i*(r i).1) • p.e i) x := contDiffAt_const.smul h₁
  have h₄ : ContDiffAt ℝ 2 ((p.nu i*(r i).2) • p.f i) x := contDiffAt_const.smul h₂
  change Lap (p.H i • ((p.S i*(r i).1) • p.e i + (p.nu i*(r i).2) • p.f i)) x = _
  have h₅ : ContDiffAt ℝ 2 ((p.S i*(r i).1) • p.e i + (p.nu i*(r i).2) • p.f i) x :=
    h₃.add h₄
  unfold Lap
  rw [InnerProductSpace.laplacian_smul _ h₅,h₃.laplacian_add h₄,
    InnerProductSpace.laplacian_smul _ h₁,InnerProductSpace.laplacian_smul _ h₂]
  rfl


end Corner.PulsePrep
