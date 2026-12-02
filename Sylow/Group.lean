module
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

def Injective {α β : Type*} (f : α → β) : Prop :=
∀ (a b : α), (f a) = (f b) → a = b

structure FinGroup (α : Type*) where
    finite : Fintype α
    mul : α → α → α
    one : α
    inv : α → α
    mul_assoc : ∀ (a b c : α), mul (mul a b) c = mul a (mul b c)
    mul_one : ∀ (a : α), mul a one = a
    one_mul : ∀ (a : α), mul one a = a
    mul_inv : ∀ (a : α), mul a (inv a) = one
    inv_mul : ∀ (a : α), mul (inv a) a = one

def univ {α : Type*} (G : FinGroup α) := G.finite.elems
def order {α : Type*} (G : FinGroup α) := Finset.card (univ G)

structure FinGroupHom (G : FinGroup α) (H : FinGroup β) where
    map : α → β 
    is_hom : ∀ (a : α) (b : α), map (G.mul a b) = H.mul (map a) (map b)

structure FinGroupAction (G: FinGroup α) (β : Type*) where
    finite : Fintype β
    map : α → β → β 
    one_act : ∀ (x : β), map G.one x = x
    is_assoc : ∀ (a b : α), ∀ (x : β),
                         map (G.mul a b) x = map b (map a x)

structure SubGroup {α : Type*} (G : FinGroup α) where
    S : Finset α
    subset : S ⊆ G.finite.elems
    one_member : G.one ∈ S
    mul_closed : ∀ (x y : α), x ∈ S → y ∈ S → G.mul x y ∈ S
    inv_closed : ∀ (x : α), x ∈ S → G.inv x ∈ S

def orbit {α β: Type*}[Fintype β] (G : FinGroup α)(A : FinGroupAction G β) (x : β) : Set β :=
    { b : β | ∃ g : α, b = A.map g x }

def Stab {α β : Type*}[Fintype β] (G : FinGroup α)(A : FinGroupAction G β)(x : β) : Set α :=
    { g : α | A.map g x = x }


def Divides (a b : Nat) : Prop := ∃ (k : Nat), b = k * a

infixl:10 " | " => Divides

def Prime (p : Nat) : Prop := ∀ (a : Nat), Divides a p → (a = 1) ∨ (a = p)

def Coprime (a b : Nat) : Prop :=
¬ ∃ (c : Nat), (c ≠ 1) ∧ (Divides c a) ∧ (Divides c b)

theorem sylow_1
{α : Type*} (G : FinGroup α) (p k : Nat) (hp : Prime p) (hkp : k > 0) (hdiv : p^k | order G) (hmax : p^(k+1) | order G) :
   ∃ (H : SubGroup G), Finset.card H.S = p^k := by
   sorry

def left_mul {α : Type*}[Fintype α](G : FinGroup α) : FinGroupAction G α :=
{
    map := fun g x => G.mul g x
    one_act := by sorry
    is_assoc := by sorry
}

def conj {α : Type*}[Fintype α](G : FinGroup α) : FinGroupAction G α :=
{
    map := fun g x => G.mul (G.mul (G.inv g) x) g
    one_act := by sorry
    is_assoc := by sorry
}

theorem lemma_1
(G : FinGroup n)(hn : n = p^k*m)(hp : Prime p)(hpm : ¬ Divides p m) :
True := by
    sorry
