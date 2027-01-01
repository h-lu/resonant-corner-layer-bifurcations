module
public import Resonant.ShellSmall.Near
public import Resonant.ShellSelect.Result
public import Resonant.Shell.Exterior

@[expose] public noncomputable section
namespace Corner.ShellFinal
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open ShellFree ShellSelect ShellUpper
variable {S : Set (Field N)} {J : ℕ → ℕ}

lemma degrees_sub (hd : Degrees H J) {σ : ℕ → ℕ} (hs : StrictMono σ) :
    Degrees (H ∘ σ) (J ∘ σ) := by
  obtain ⟨hj,he,c,hc,C,hC,ht⟩ := hd
  exact ⟨hj.comp hs,fun i => he (σ i),c,hc,C,hC,fun i => ht (σ i)⟩

lemma extras (hN : 2 ≤ N) (hc : Cut χ (1/4)) (ha : a ≠ 0) (hr : r < 1/5)
    (hp : Shared p (marked N k I χ a) r) {w : Windows}
    (hu : ∀ j, ∀ t : ℝ, |t| ≤ (w.H j)^w.power →
      Classified ((shell N).mean p) w.B w.M 0 (timeH (w.H j) t)) :
    ShellExtras ((shell N).mean p) w := by
  have hm := read_mark hp hr hc ha
  refine ⟨free_pair hm,boundary_zero hp hr hc,fun j t ht => ?_⟩
  obtain ⟨u,hw,hb,hq⟩ := hu j t ht
  exact ⟨u,hw,hb,fun f hf => ⟨free_solution hN hm hf,hq f hf⟩⟩

abbrev tagged (N k : ℕ) (I : ℝ) (χ : Line) (a : ℝ) :=
  (shell N).mean (marked N k I χ a)

theorem realize (hN : 2 ≤ N) (hs : SeedOK v N k I χ) (ha : 0 < a)
    (hr : r < 1/5) (hg : Degrees H J)
    (ho : ∀ j, Count (tagged N k I χ a) (H j) (U (H j)) (Iio (-(H j^L))) (offset N (J j)))
    (hw : Chosen v (tagged N k I χ a) (sphere N) U H L r S) :
    ShellFamily v N S := by
  obtain ⟨w,σ,n,b,p,P,hσ,hh,hb,hp,he,hn,hg',hc,ht⟩ := hw
  have hu : Degrees w.H (J ∘ σ) := hh.symm ▸ degrees_sub hg hσ
  have hf : n = (fun j => offset N ((J ∘ σ) j)) := by
    rw [hh] at hn
    exact funext fun j => (hn j).unique (ho (σ j))
  have heq : b = v.a := alpha_unique hb (fun _ hx => jet_alpha (marked_jets hs) hx)
  rw [hf,heq] at hg'
  have ht' : ∀ z, Shared (p z) (marked N k I χ a) r := he
  refine ⟨geometry hN,surface,w,J ∘ σ,p,P,hu,hp,?_,?_,fun z =>
    extras hN hs.2.2.2 ha.ne' hr (ht' z) (hc z),ht⟩
  · intro z z' x hx h₁
    exact (agrees (ht' z) hr hx h₁).trans (agrees (ht' z') hr hx h₁).symm
  rw [surface]
  exact hg'

end Corner.ShellFinal
